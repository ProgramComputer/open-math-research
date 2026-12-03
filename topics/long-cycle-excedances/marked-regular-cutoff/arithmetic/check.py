"""Build the exact occupation slab certificates on the pinned Lean toolchain."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parent.parent
FIXTURE_COMMIT = "b78513fc3ea36310093c02ada56cc88964b15303"
FIXTURE_PATH = "topics/long-cycle-excedances/marked-regular-cutoff/occupancy-results.json"
FIXTURE_SHA = "00befd96e78f74f1abbafcb8d3001faca30919b19fd869654fd92ebd4fff3e3d"
SUPPLEMENT_COMMIT = "a4f16eef6759df4fecfc59434b1efc759f59f5d9"
SUPPLEMENT_PATH = "topics/long-cycle-excedances/marked-regular-cutoff/occupancy-200-results.json"
SUPPLEMENT_SHA = "f4e2b69a188cd0b86c5f5aa8f356db4b6d4d06151647eb5cac8e8b94e9744d6d"
ADAPTIVE_COMMIT = "589dd310dce74697d7c21e52963a53de6cbd9d9f"
ADAPTIVE_PATH = "topics/long-cycle-excedances/marked-regular-cutoff/occupancy-adaptive-results.json"
ADAPTIVE_SHA = "2d404e0c8c0a5ea4527b77fee01e36ea0a6aa3730a7aacb522f7be96ff5f2b27"
PHYSICAL_COMMIT = "7f6cf17a76bb372823b97217b023896cfed1f12d"
PHYSICAL_PATH = "topics/long-cycle-excedances/marked-regular-cutoff/occupancy-physical-results.json"
PHYSICAL_SHA = "18b0876a3df498d28fd81e9f98024e48ee32abc63c7b7a6193948c17abc6b0eb"
HIGHER_COMMIT = "38b84fcf2d5d4e5eab06fe2ceb3ddc98fbbbc9f7"
HIGHER_PATH = "topics/long-cycle-excedances/marked-regular-cutoff/arithmetic/occupancy-physical-higher-results.json"
HIGHER_SHA = "87117da43e7f025c998b00ae6c189ab43ebf83a7a309622d267f499a63228d84"
UPPER_COMMIT = "f872cd05881c2b9219aa872f27a674c74683aa0b"
UPPER_PATH = "topics/long-cycle-excedances/marked-regular-cutoff/arithmetic/occupancy-physical-upper-results.json"
UPPER_SHA = "d798cc8563cf531dc6c66bb319e65f1e7d1f261878da79d53acd3089337b7604"
PREFIX = "OpenMathResearch.LongCycleExcedances.OccupationCertificate"
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def checked_compile(project, module, declarations, common, objects):
    source = project / f"{module}.lean"
    digest = sha256(source.read_bytes()).hexdigest()
    print(f"Compile {module} source-sha256={digest}", flush=True)
    run = common["run"]
    result = run(project, "lake", "env", "lean", "-DwarningAsError=true",
                 "-o", str(objects / f"{module}.olean"), str(source), capture=True)
    print(result, end="", flush=True)
    reports = {name: {entry.strip() for entry in report.split(",") if entry.strip()}
               for name, report in AXIOMS.findall(result)}
    if set(reports) != set(declarations):
        raise ValueError(f"Unexpected axiom declarations in {module}: {sorted(reports)}")
    for name, axioms in reports.items():
        if axioms - common["ALLOWED"]:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(axioms)}")
    run(project, "lake", "env", "leanchecker", "--verbose", module)
    print(f"kernel_replay_exit=0 {module}", flush=True)


def read_fixture(project, commit, path, expected_sha):
    fixture = subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=HERE)
    if sha256(fixture).hexdigest() != expected_sha:
        raise ValueError(f"Unexpected fixture hash at {commit}:{path}")
    local = project / Path(path).name
    local.write_bytes(fixture)
    print(f"Fixture {commit} sha256={expected_sha}", flush=True)
    return local


def save_object(project, objects, module, output):
    source = project / f"{module}.lean"
    target = output / f"{module}.olean"
    shutil.copyfile(objects / target.name, target)
    shutil.copyfile(source, output / source.name)
    (output / f"{module}.json").write_text(json.dumps({
        "source": sha256(source.read_bytes()).hexdigest(),
        "object": sha256(target.read_bytes()).hexdigest(),
    }))


def reuse_object(project, objects, module, archive):
    source = project / f"{module}.lean"
    manifest, = archive.rglob(f"{module}.json")
    target = manifest.with_suffix(".olean")
    expected = {"source": sha256(source.read_bytes()).hexdigest(),
                "object": sha256(target.read_bytes()).hexdigest()}
    if json.loads(manifest.read_text()) != expected:
        raise ValueError(f"Mismatched source or object for {module}")
    shutil.copyfile(target, objects / target.name)
    print(f"Reuse {module} source-sha256={expected['source']} "
          f"object-sha256={expected['object']}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, default=19)
    parser.add_argument("--cached", action="store_true", help="use checked shared radial lookups")
    parser.add_argument("--split", action="store_true", help="check each distinguished head separately")
    parser.add_argument("--split-from", type=int, help="use separate heads from this row index")
    parser.add_argument("--dispatch", choices=("whole", "high", "both", "cutoff200"),
                        help="also check the indicated exact slab selector")
    parser.add_argument("--retain", type=Path, help="preserve sources and objects from successful replays")
    parser.add_argument("--objects", type=Path, help="reuse authenticated objects for dispatch")
    args = parser.parse_args()
    split_mode = args.split or (args.split_from is not None and args.split_from < args.stop)
    if split_mode:
        args.cached = True
    if args.objects and not args.dispatch:
        parser.error("reuse is for composing a selector from checked slab modules")
    if args.retain:
        args.retain.mkdir(parents=True)
    if not 0 <= args.start < args.stop <= 193:
        parser.error("choose a nonempty row span between 0 and 193")
    if args.dispatch in ("whole", "both") and (args.start != 0 or args.stop < 19):
        parser.error("the whole-band selector requires rows 0 through 18")
    if args.dispatch in ("high", "both") and (args.start > 19 or args.stop < 146):
        parser.error("the high-angle selector requires rows 19 through 145")
    if args.dispatch == "cutoff200" and (args.start > 146 or args.stop != 155):
        parser.error("the cutoff-200 selector requires rows 146 through 154")
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    common = runpy.run_path(str(TOPIC / "lean/common-pin/check.py"))
    project = args.project.resolve()
    project.mkdir(parents=True)
    common["prepare"](project)
    run = common["run"]
    compiler = run(project, "lean", "--version", capture=True).strip()
    if common["COMPILER"] not in compiler:
        raise ValueError(f"Unexpected compiler {compiler}")
    print(compiler, flush=True)
    run(project, "lake", "exe", "cache", "get")
    mathlib = run(project, "git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD", capture=True).strip()
    if mathlib != common["MATHLIB"]:
        raise ValueError(f"Unexpected mathlib {mathlib}")
    print(f"mathlib {mathlib}", flush=True)

    fixture_path = read_fixture(project, FIXTURE_COMMIT, FIXTURE_PATH, FIXTURE_SHA)
    generator_args = ["--start", str(args.start), "--stop", str(args.stop)]
    if args.start < 155 and 146 < args.stop:
        supplement = read_fixture(project, SUPPLEMENT_COMMIT, SUPPLEMENT_PATH, SUPPLEMENT_SHA)
        generator_args.extend(["--supplemental", str(supplement)])
    if args.start < 169 and 155 < args.stop:
        adaptive = read_fixture(project, ADAPTIVE_COMMIT, ADAPTIVE_PATH, ADAPTIVE_SHA)
        generator_args.extend(["--adaptive", str(adaptive)])
    if args.start < 187 and 169 < args.stop:
        physical = read_fixture(project, PHYSICAL_COMMIT, PHYSICAL_PATH, PHYSICAL_SHA)
        generator_args.extend(["--physical", str(physical)])
    if args.start < 190 and 187 < args.stop:
        higher = read_fixture(project, HIGHER_COMMIT, HIGHER_PATH, HIGHER_SHA)
        generator_args.extend(["--physical-higher", str(higher)])
    if 190 < args.stop:
        upper = read_fixture(project, UPPER_COMMIT, UPPER_PATH, UPPER_SHA)
        generator_args.extend(["--physical-upper", str(upper)])
    if args.cached:
        generator_args.append("--cached")
    if args.split:
        generator_args.append("--split")
    if args.split_from is not None:
        generator_args.extend(["--split-from", str(args.split_from)])
    if args.dispatch:
        generator_args.extend(["--dispatch", args.dispatch])
    run(project, sys.executable, "-B", str(HERE / "generate.py"), str(fixture_path), str(project),
        *generator_args)
    objects = project / ".lake/build/lib/lean"
    objects.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "OccupationCertificate.lean", project / "OccupationCertificate.lean")
    checked_compile(project, "OccupationCertificate",
                    [f"{PREFIX}.{name}" for name in ("radial_le_kernel", "recurrence_le_units",
                                                       "SlabCertificate.numeric_positive")],
                    common, objects)
    if args.cached:
        shutil.copyfile(HERE / "OccupationFastArithmetic.lean", project / "OccupationFastArithmetic.lean")
        checked_compile(project, "OccupationFastArithmetic", [f"{PREFIX}.{lemma}" for lemma in
                        ("cachedCosts_eq", "certificateOfCachedChecks")], common, objects)
    if split_mode:
        shutil.copyfile(HERE / "OccupationSplitArithmetic.lean", project / "OccupationSplitArithmetic.lean")
        checked_compile(project, "OccupationSplitArithmetic", [f"{PREFIX}.certificateOfSplitChecks"],
                        common, objects)
    for index in range(args.start, args.stop):
        module = f"OccupationSlab{index:03d}"
        if args.objects:
            reuse_object(project, objects, module, args.objects)
        else:
            checked_compile(project, module, [f"{PREFIX}.Row{index:03d}.certificate"], common, objects)
        if args.retain:
            save_object(project, objects, module, args.retain)
    bundle = ["OccupationCertificate"]
    if args.cached:
        bundle.append("OccupationFastArithmetic")
    if split_mode:
        bundle.append("OccupationSplitArithmetic")
    if args.dispatch:
        shutil.copyfile(HERE / "OccupationDispatch.lean", project / "OccupationDispatch.lean")
        checked_compile(project, "OccupationDispatch", [f"{PREFIX}.{lemma}_of_check" for lemma in
                        ("boundary", "three_four", "band", "high_angle")], common, objects)
        bundle.append("OccupationDispatch")
    if args.dispatch in ("whole", "both"):
        checked_compile(project, "OccupationWholeBandSlabs", [f"{PREFIX}.{lemma}_certificate" for lemma in
                        ("boundary", "three_four", "large_cutoff")], common, objects)
        bundle.append("OccupationWholeBandSlabs")
    if args.dispatch in ("high", "both"):
        checked_compile(project, "OccupationHighAngleSlabs", [f"{PREFIX}.high_angle_certificate"],
                        common, objects)
        bundle.append("OccupationHighAngleSlabs")
    if args.dispatch == "cutoff200":
        checked_compile(project, "OccupationCutoff200Slabs", [f"{PREFIX}.cutoff_200_certificate"],
                        common, objects)
        bundle.append("OccupationCutoff200Slabs")
    if args.retain and args.dispatch:
        for module in bundle:
            save_object(project, objects, module, args.retain)
    if args.objects:
        print(f"PASS: composed selectors using slab rows {args.start} through {args.stop - 1}", flush=True)
    else:
        print(f"PASS: exact slab rows {args.start} through {args.stop - 1}, "
              f"{args.stop - args.start + 1 + args.cached + split_mode} arithmetic replays", flush=True)


if __name__ == "__main__":
    main()

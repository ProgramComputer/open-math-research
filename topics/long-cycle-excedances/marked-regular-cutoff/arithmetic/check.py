"""Build the exact occupation slab certificates on the pinned Lean toolchain."""

import argparse
from hashlib import sha256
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, default=19)
    args = parser.parse_args()
    assert 0 <= args.start < args.stop <= 146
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

    fixture = subprocess.check_output(["git", "show", f"{FIXTURE_COMMIT}:{FIXTURE_PATH}"], cwd=HERE)
    if sha256(fixture).hexdigest() != FIXTURE_SHA:
        raise ValueError("Unexpected occupation result fixture hash")
    fixture_path = project / "occupancy-results.json"
    fixture_path.write_bytes(fixture)
    print(f"Fixture {FIXTURE_COMMIT} sha256={FIXTURE_SHA}", flush=True)
    run(project, sys.executable, "-B", str(HERE / "generate.py"), str(fixture_path), str(project),
        "--start", str(args.start), "--stop", str(args.stop))
    objects = project / ".lake/build/lib/lean"
    objects.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "OccupationCertificate.lean", project / "OccupationCertificate.lean")
    checked_compile(project, "OccupationCertificate",
                    [f"{PREFIX}.{name}" for name in ("radial_le_kernel", "recurrence_le_units",
                                                       "SlabCertificate.numeric_positive")],
                    common, objects)
    for index in range(args.start, args.stop):
        checked_compile(project, f"OccupationSlab{index:03d}", [f"{PREFIX}.Row{index:03d}.certificate"],
                        common, objects)
    print(f"PASS: exact slab rows {args.start} through {args.stop - 1}, "
          f"{args.stop - args.start + 1} Lean kernel replays", flush=True)


if __name__ == "__main__":
    main()

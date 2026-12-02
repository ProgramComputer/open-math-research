"""Rebuild Bowen Zuo's cutoff-three release and compare the actual adjacent rows."""
import argparse
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import runpy
import subprocess
import sys


HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE.parent / "rebuild.py"))
TAG, COMMIT, _, _, LOCK = shared["PINS"][4]  # cutoffs three and four share this release
IMPORT = re.compile(r"^(?:(?:public|private|meta)[ \t]+)*import[ \t]+([^\n]+)", re.M)
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
CLAIM = "LongCycleBounds.IndependentCutoffThreeClaim"
AUDIT = "IndependentCutoffThreeAudit"


def inventory(project):
    sources = {}
    def visit(module):
        if module in sources:
            return
        path = Path(*module.split(".")).with_suffix(".lean")
        raw = (project / path).read_bytes()
        if module not in (AUDIT, CLAIM):
            tagged = subprocess.check_output(["git", "show", f"{COMMIT}:{path}"], cwd=project)
            if raw != tagged:
                raise ValueError(f"Supplying source differs from its tagged bytes: {path}")
        sources[module] = sha256(raw).hexdigest()
        for group in IMPORT.findall(raw.decode()):
            for dep in group.partition("--")[0].split():
                if (project / Path(*dep.split(".")).with_suffix(".lean")).is_file():
                    visit(dep)
    visit(AUDIT)
    return dict(sorted(sources.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--source-only", action="store_true")
    args = parser.parse_args()
    output = args.directory.resolve()
    output.mkdir(parents=True, exist_ok=True)
    project = output / "release"
    subprocess.run(["git", "clone", "--depth", "1", "--branch", TAG, shared["REPO"], str(project)],
                   check=True)
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=project, text=True).strip()
    if head != COMMIT:
        raise ValueError(f"Unexpected tagged release: {head}")
    print(f"{TAG} {COMMIT}", flush=True)
    shared["check_digest"](project / "lake-manifest.json", LOCK)
    lock = json.loads((project / "lake-manifest.json").read_text())
    assert [p["rev"] for p in lock["packages"] if p["name"] == "mathlib"] == [shared["MATHLIB"]]
    assert (project / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
    comparator = project / Path(*CLAIM.split(".")).with_suffix(".lean")
    source = (HERE / "OriginalClaim.lean").read_bytes()
    with comparator.open("xb") as f:
        f.write(source)
    upstream = (project / "FixedThreeAllAudit.lean").read_text()
    with (project / f"{AUDIT}.lean").open("x") as f:
        f.write(f"import {CLAIM}\n" + upstream + "\n#print LongCycles.enumerator\n"
                "#print LongCycles.Allowed\n#print LongCycles.excedances\n"
                "#print LongCycleFinite.StrictNegativeInterlacing\n#print LongCycles.WeakRealInterlacing\n"
                "#check @IndependentCutoffThree.from_lower_size\n"
                "#print axioms IndependentCutoffThree.from_lower_size\n")
    sources = inventory(project)
    (output / "sources.json").write_text(json.dumps(sources, indent=2) + "\n")
    print(f"Authenticated {len(sources)-2} supplying sources; compared the two audit inputs.", flush=True)
    if args.source_only:
        return
    version = subprocess.check_output(["lean", "--version"], cwd=project, text=True).strip()
    if "version 4.33.1," not in version or COMPILER not in version:
        raise ValueError(f"Unexpected compiler: {version}")
    print(version, flush=True)
    subprocess.run(["lake", "--version"], cwd=project, check=True)
    subprocess.run([sys.executable, "-Bu", "scripts/verify_lean.py", str(project), AUDIT, "--serial"],
                   cwd=project, env=dict(os.environ, LEAN_NUM_THREADS="1"), check=True)


if __name__ == "__main__":
    main()

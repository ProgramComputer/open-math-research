"""Replay the original minor-pole sums for the intermediate widened circle."""
import argparse
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parents[2]
LEAN = TOPIC / "lean"
GENERIC = "OpenMathResearch.IntermediateMinorPoles."


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--retained-imports", type=Path)
    args = parser.parse_args()
    project = args.project.resolve()
    command = [sys.executable, "-Bu", str(LEAN / "fourier-small-residues/check.py"), str(project)]
    if args.retained_imports:
        command.extend(["--retained-imports", str(args.retained_imports.resolve(strict=True))])
    subprocess.run(command, check=True)

    high = runpy.run_path(str(LEAN / "fourier-high-height/check.py"))
    modules = (
        (TOPIC / "color-load-bounds/IntermediateBinomialPeak.lean", high["GENERIC"]),
        *((HERE / (stem + ".lean"), GENERIC) for stem in
          ("IntermediateMinorArithmetic", "IntermediateMinorGeometry", "IntermediateMinorDensity")),
        (HERE / "IntermediateMinorChord.lean", high["ORIGINAL"]),
        (HERE / "RepositoryIntermediateWideMinorSums.lean", high["ORIGINAL"]),
    )
    count = sum(high["check_module"](project, src, namespace) for src, namespace in modules)
    print(f"PASS: {len(modules)} focused modules replayed and {count} declarations audited.")


if __name__ == "__main__":
    main()

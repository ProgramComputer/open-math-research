"""Check all archived original signed angular windows at cutoff thirteen."""
import argparse
from hashlib import sha256
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SIGNS = runpy.run_path(str(HERE.parent / "intermediate-sign-reflection/check.py"))
GEOMETRY = {"AngularLedgerPlacement", "AngularPlacementGeometry", "AngularPlacementEnvelope", "AngularPlacementCheck"}
DIGEST = "4b5a5b13a2d81f6c9f17f6f5e9b9f0a5792cc047e894167e414049f5f60f11f4"


def check(project, imports, adaptive=False):
    if adaptive:
        SIGNS["check"](project, imports, 13, 60, 12, adaptive=True, gap_block=64,
                       packed_recurrence=True)
    else:
        SIGNS["check"](project, imports, 13, 60, 12)
    closure = SIGNS["CLOSURE"]
    ordered, frozen = closure["plan"]("AngularLedgerPlacement", GEOMETRY, SIGNS["SOURCE_DIRS"])
    closure["compile_closure"](project, ordered, frozen, new=GEOMETRY,
                               final="OpenMathResearch.LongCycleExcedances.originalGapPlacement_of_table",
                               strict=True, reuse=True)
    generated = project / "generated-ledger-13" / "Cutoff13Geometry.lean"
    subprocess.run([sys.executable, "-B", HERE / "generate-cutoff13-geometry.py", generated], check=True)
    if sha256(generated.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("unexpected original-gap geometry source")
    SIGNS["AUDIT"](project, "Cutoff13Geometry", {"actual_geometry"}, generated)
    SIGNS["AUDIT"](project, "OriginalCutoff13Windows", {"ledger_placement_identity", "original_signed_windows"},
                   HERE / "OriginalCutoff13Windows.lean")
    print("PASS: all 239 archived cutoff-thirteen windows on the original adjacent rows")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("imports", type=Path, nargs="?")
    args = parser.parse_args()
    imports = args.imports.resolve(strict=True) if args.imports else None
    check(args.project.resolve(), imports)


if __name__ == "__main__":
    main()

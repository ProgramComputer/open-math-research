"""Generate a closed Lean certificate for all distinct archived angular samples."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
GRID = runpy.run_path(str(HERE / "check-log-grid.py"))
CHUNK = 128


def write_certificate(rows, path):
    lines = [
        "import AngularFenceData",
        "",
        "namespace OpenMathResearch.LongCycleExcedances.ArchivedAngles",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 0",
        "",
    ]
    names = []
    for start in range(0, len(rows), CHUNK):
        name = f"fences{start // CHUNK}"
        names.append(name)
        lines.append(f"def {name} : List AngularFence := [")
        entries = ["  ⟨" + ", ".join(map(str, row)) + "⟩" for row in rows[start:start + CHUNK]]
        lines.append(",\n".join(entries) + "]")
        lines.extend([
            f"theorem {name}_ok : {name}.all AngularFence.OK = true := by decide +kernel",
            "",
        ])
    lines.extend([
        "def blocks : List (List AngularFence) := [" + ", ".join(names) + "]",
        "theorem blocks_ok : blocks.all (fun row => row.all AngularFence.OK) = true := by",
        "  simp only [blocks, List.all_cons, List.all_nil, Bool.true_and,",
        "    " + ", ".join(n + "_ok" for n in names) + "]",
        "#print axioms blocks_ok",
        "end OpenMathResearch.LongCycleExcedances.ArchivedAngles",
    ])
    path.write_text("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="destination for ArchivedAngularFences.lean")
    args = parser.parse_args()
    bounds, records, pairs = GRID["PLACEMENT"]["archived_bounds"]()
    rows = [GRID["fence"](t, *interval) for t, interval in sorted(bounds.items())]
    if len(rows) != 12795:
        raise ValueError("unexpected number of distinct archived angles")
    write_certificate(rows, args.output)
    print(f"{len(rows)} reduced angles, {records} windows, {pairs} nonempty pairs")


if __name__ == "__main__":
    main()

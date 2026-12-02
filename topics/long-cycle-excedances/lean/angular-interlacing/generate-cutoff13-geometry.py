"""Generate the geometry proof for every archived gap at cutoff thirteen."""
import argparse
from collections import defaultdict
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
GRID = runpy.run_path(str(HERE / "check-log-grid.py"))
PLACEMENT = GRID["PLACEMENT"]


def original_rows():
    read = PLACEMENT["read"]
    manifest = json.loads(read("manifest.json"))
    digest = sha256()
    rows = defaultdict(list)
    for shard in manifest["shards"]:
        compressed = read(shard["file"])
        if sha256(compressed).hexdigest() != shard["gzip_sha256"]:
            raise ValueError(shard["file"])
        for line in gzip.decompress(compressed).splitlines(keepends=True):
            n, k, j, a, ae, b, be = map(int, line.split(b","))
            if k == 13:
                digest.update(line)
                rows[n].append((j, a, ae, b, be))
    expected = next(item for item in manifest["thresholds"] if item["k"] == 13)
    if digest.hexdigest() != expected["sha256"]:
        raise ValueError("unexpected cutoff-thirteen ledger digest")
    return rows


def lean_list(entries):
    return "[\n" + ",\n".join(entries) + "]"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    output = parser.parse_args().output
    rows = original_rows()
    labels = sorted(rows)
    fractions = sorted({Fraction(rank + offset, n)
                        for n, records in rows.items() for rank, *_ in records for offset in (0, 1)})
    count = sum(map(len, rows.values()))
    if (count, len(fractions), labels) != (239, 248, list(range(251, 260))):
        raise ValueError("unexpected extent of the cutoff-thirteen ledger")
    bounds, _, _ = PLACEMENT["archived_bounds"]()
    index = {t: i for i, t in enumerate(fractions)}
    code = [
        "import AngularLedgerPlacement", "", "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 0", "namespace CheckedCutoff13Geometry",
        "open OpenMathResearch.LongCycleExcedances WitnessLedger",
    ]
    for i, t in enumerate(fractions):
        data = ",".join(map(str, GRID["fence"](t, *bounds[t])))
        code.append(f"def fence{i} : AngularFence := ⟨{data}⟩")
    for n in labels:
        records = rows[n]
        gaps = lean_list(f"⟨{n},13,{j},⟨{a},{ae}⟩,⟨{b},{be}⟩⟩" for j, a, ae, b, be in records)
        fences = lean_list(f"(fence{index[Fraction(j,n)]},fence{index[Fraction(j+1,n)]})"
                           for j, *_ in records)
        code += [
            f"def gaps{n} : List Gap := {gaps}",
            f"def witnesses{n} : List (AngularFence × AngularFence) := {fences}",
            f"theorem geometry{n} : angularGapTable gaps{n} witnesses{n} = true := by decide +kernel",
        ]
    code += [
        "def gaps := " + " ++ ".join(f"gaps{n}" for n in labels),
        "theorem actual_geometry (g : Gap) (hg : g ∈ gaps) : originalGapPlacement g := by",
        "  simp only [gaps, List.mem_append, or_assoc] at hg",
        "  rcases hg with " + " | ".join("h" for _ in labels),
        *[f"  · exact originalGapPlacement_of_table geometry{n} h" for n in labels],
        "#print axioms actual_geometry", "end CheckedCutoff13Geometry",
    ]
    output.write_text("\n".join(code) + "\n")
    print(f"{count} archived gaps, {len(fractions)} reduced angles, old sizes {labels[0]} through {labels[-1]}")


if __name__ == "__main__":
    main()

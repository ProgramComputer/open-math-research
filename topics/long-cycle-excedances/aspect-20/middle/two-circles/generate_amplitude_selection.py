"""Generate the cutoff and height selection proofs for the rational ledger."""

import argparse
from pathlib import Path

from check_rational import HEIGHT_ENDPOINTS, groups
from generate_reified_amplitude import NAMESPACE


def write_groups(output):
    lines = [
        "import RationalAmplitudeSelection",
        "import RationalAmplitudeWeights",
        "",
        "set_option maxRecDepth 50000",
        "set_option maxHeartbeats 0",
        f"namespace {NAMESPACE}.CheckedCutoffs",
        "",
        "def entries : List CertifiedCutoffGroup := [",
    ]
    for first, last, _ in groups():
        factor = f"Weights.at{first}"
        lines.append(f"  ⟨{first},{last},{factor},{factor}_valid,{factor}_length⟩,")
    lines[-1] = lines[-1].removesuffix(",")
    lines.extend([
        "]",
        "",
        "theorem coverage : CutoffGroupsCover entries := by",
        "  apply cutoffGroupsCover_of_check",
        "  decide +kernel",
        "",
        f"end {NAMESPACE}.CheckedCutoffs",
    ])
    (output / "RationalAmplitudeCheckedCutoffs.lean").write_text("\n".join(lines) + "\n")


def height_proof(index):
    h = f"Height{index:03}"
    a, b = HEIGHT_ENDPOINTS[index:index+2]
    return [
        f"namespace {NAMESPACE}.{h}Selected",
        "",
        f"private theorem keys : {h}.boxes.map boxKey =",
        "    CheckedCutoffs.entries.map CertifiedCutoffGroup.key := by rfl",
        "",
        f"theorem budget (frequency : AllFrequencies) : HeightBudget {a} {b} :=",
        f"  selectedHeightBudget frequency CheckedCutoffs.coverage keys {h}.cost_count",
        f"    {h}Trace.initial {h}Trace.certifiedTrace {h}Link.costs_match",
        f"    {h}Link.box_layout {h}.scalarAccepted",
        "",
        f"end {NAMESPACE}.{h}Selected",
    ]


def joined_budget(theorems):
    if len(theorems) == 1:
        return f"{theorems[0]} frequency"
    middle = len(theorems) // 2
    left = joined_budget(theorems[:middle])
    right = joined_budget(theorems[middle:])
    return f"HeightBudget.join ({left}) ({right})"


def write_join(output, name, first, last, imports, theorems, subproofs=()):
    lines = [f"import RationalAmplitude{i}" for i in imports]
    lines.extend(["", "set_option maxRecDepth 50000", "set_option maxHeartbeats 0", ""])
    for proof in subproofs:
        lines.extend(proof)
        lines.append("")
    lines.extend([
        f"namespace {NAMESPACE}.{name}",
        "",
        f"theorem budget (frequency : AllFrequencies) : HeightBudget {first} {last} :=",
        f"  {joined_budget(theorems)}",
        "",
        f"end {NAMESPACE}.{name}",
    ])
    (output / f"RationalAmplitude{name}.lean").write_text("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    options = parser.parse_args()
    output = options.output
    output.mkdir(exist_ok=True, parents=True)
    write_groups(output)
    count = len(HEIGHT_ENDPOINTS)-1
    batches = []
    for start in range(0, count, 8):
        stop = min(start+8, count)
        name = f"HeightBatch{start:03}"
        batches.append(name)
        heights = [f"Height{i:03}" for i in range(start, stop)]
        imports = ["CheckedCutoffs", *(f"{height}Link" for height in heights)]
        write_join(output, name, HEIGHT_ENDPOINTS[start], HEIGHT_ENDPOINTS[stop],
                   imports, [f"{height}Selected.budget" for height in heights],
                   (height_proof(i) for i in range(start, stop)))
    write_join(output, "AllHeights", HEIGHT_ENDPOINTS[0], HEIGHT_ENDPOINTS[-1],
               batches, [f"{i}.budget" for i in batches])


if __name__ == "__main__":
    main()

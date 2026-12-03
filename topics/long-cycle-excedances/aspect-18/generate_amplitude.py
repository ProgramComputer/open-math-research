"""Generate Lean ledgers and their height/cutoff selection proofs for aspect 18."""
import argparse
from fractions import Fraction
from pathlib import Path
import sys

SOURCE = Path(__file__).resolve().parents[1] / "aspect-20/middle/two-circles"
sys.path.insert(0, str(SOURCE))
from check_rational import HEIGHT_ENDPOINTS, groups, test
from generate_height_blocks import write_height_blocks
from generate_reified_amplitude import NAMESPACE, write_height, write_weights

FIRST, LAST, DIVISOR = 50, 454, 24
BUDGET = "1000 18 2 (17/8)"


def validate_arithmetic(cutoffs):
    worst = None
    for lo, hi in zip(HEIGHT_ENDPOINTS, HEIGHT_ENDPOINTS[1:]):
        for log, first, last, isolated in test(lo, hi, cutoffs, 1000, 18, 2):
            assert log < -Fraction(17, 8), (lo, hi, first, last, isolated, log)
            candidate = log, lo, hi, first, last
            worst = candidate if worst is None else max(worst, candidate)
    log, lo, hi, first, last = worst
    ceiling = -(-log.numerator * 10**6 // log.denominator)
    print(f"{len(cutoffs)} cutoff groups, {len(HEIGHT_ENDPOINTS)-1} height intervals")
    print(f"Worst log ratio ≤ {ceiling}/10^6 at {(lo, hi, first, last)}")


def cutoff_proof(output, cutoffs):
    source = [
        "import RationalAmplitudeSelection",
        "import Aspect18Weights",
        "",
        "set_option maxRecDepth 50000",
        "set_option maxHeartbeats 0",
        f"namespace {NAMESPACE}.Aspect18Cutoffs",
        "",
        "def entries : List CertifiedCutoffGroup := [",
    ]
    for first, last, _ in cutoffs:
        factor = f"Aspect18Weights.at{first}"
        source.append(f"  ⟨{first},{last},{factor},{factor}_valid,{factor}_length⟩,")
    source[-1] = source[-1].removesuffix(",")
    source.extend([
        "]",
        "",
        f"theorem coverage : CutoffGroupsCoverAt {FIRST} {LAST} entries := by",
        "  apply cutoffGroupsCoverAt_of_check",
        "  decide +kernel",
        "",
        f"end {NAMESPACE}.Aspect18Cutoffs",
    ])
    (output / "Aspect18Cutoffs.lean").write_text("\n".join(source) + "\n")


def height_proof(index):
    h = f"Aspect18Height{index:03}"
    trace = f"Height{index:03}Trace"
    a, b = HEIGHT_ENDPOINTS[index:index+2]
    return [
        f"namespace {NAMESPACE}.{h}Selected",
        "",
        f"private theorem keys : {h}.boxes.map boxKey =",
        "    Aspect18Cutoffs.entries.map CertifiedCutoffGroup.key := by rfl",
        "",
        f"theorem budget (frequency : AllFrequencies) : HeightBudgetAt {a} {b} {FIRST} {LAST} {BUDGET} :=",
        f"  selectedHeightBudgetAt frequency Aspect18Cutoffs.coverage (by decide) (by decide) (by decide)",
        f"    keys {h}.cost_count {trace}.initial {trace}.certifiedTrace {h}Link.costs_match",
        f"    {h}Link.box_layout {h}.scalarAccepted",
        "",
        f"end {NAMESPACE}.{h}Selected",
        "",
    ]


def joined_budget(theorems):
    if len(theorems) == 1:
        return f"{theorems[0]} frequency"
    middle = len(theorems) // 2
    left = joined_budget(theorems[:middle])
    right = joined_budget(theorems[middle:])
    return f"HeightBudgetAt.join ({left}) ({right})"


def write_join(output, name, first, last, imports, theorems, subproofs=()):
    lines = [f"import {i}" for i in imports]
    lines.extend(["", "set_option maxRecDepth 50000", "set_option maxHeartbeats 0", ""])
    for proof in subproofs:
        lines.extend(proof)
    lines.extend([
        f"namespace {NAMESPACE}.{name}",
        "",
        f"theorem budget (frequency : AllFrequencies) : HeightBudgetAt {first} {last} {FIRST} {LAST} {BUDGET} :=",
        f"  {joined_budget(theorems)}",
        "",
        f"end {NAMESPACE}.{name}",
    ])
    (output / f"{name}.lean").write_text("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?")
    args = parser.parse_args()
    cutoffs = groups(FIRST, LAST, DIVISOR)
    if args.output is None:
        validate_arithmetic(cutoffs)
        return

    output = args.output
    output.mkdir(exist_ok=True, parents=True)
    write_weights(output, cutoffs, "Aspect18Weights", "Aspect18Weights")
    cutoff_proof(output, cutoffs)
    count = len(HEIGHT_ENDPOINTS)-1
    batches = []
    for start in range(0, count, 8):
        stop = min(start+8, count)
        name = f"Aspect18HeightBatch{start:03}"
        batches.append(name)
        heights = [f"Aspect18Height{i:03}" for i in range(start, stop)]
        for i in range(start, stop):
            write_height(output, i, cutoffs, prefix="Aspect18", weight_namespace="Aspect18Weights",
                         prefactor_divisor=2, check=f"acceptsAt {BUDGET}")
            write_height_blocks(output, i, 8, True, "Aspect18")
        write_join(output, name, HEIGHT_ENDPOINTS[start], HEIGHT_ENDPOINTS[stop],
                   ["Aspect18Cutoffs", *(f"{height}Link" for height in heights)],
                   [f"{height}Selected.budget" for height in heights],
                   (height_proof(i) for i in range(start, stop)))
    write_join(output, "Aspect18AllHeights", HEIGHT_ENDPOINTS[0], HEIGHT_ENDPOINTS[-1],
               batches, [f"{i}.budget" for i in batches])


if __name__ == "__main__":
    main()

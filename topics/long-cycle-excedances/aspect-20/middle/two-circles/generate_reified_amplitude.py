"""Write reproducible Lean scalar certificate modules from the rational ledger."""

import argparse
from pathlib import Path

from check_rational import DEGREE, HEIGHT_ENDPOINTS, S, groups, heights, isolated_box, prefactor_tick


NAMESPACE = "OpenMathResearch.LongCycleExcedances.RationalAmplitude"


def natural_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def write_weights(output, cutoff_groups, module="RationalAmplitudeWeights", namespace="Weights"):
    definitions = [
        "import RationalAmplitudeScalar",
        "",
        "set_option maxRecDepth 50000",
        "set_option maxHeartbeats 0",
        f"namespace {NAMESPACE}.{namespace}",
        "",
    ]
    for first, last, factors in cutoff_groups:
        definitions.extend([
            f"def at{first} : List Nat := {natural_list(factors)}",
            f"theorem at{first}_length : at{first}.length = {last-1} := by decide +kernel",
            f"theorem at{first}_valid : factorsValid {first} at{first} = true := by decide +kernel",
            "",
        ])
    definitions.append(f"end {NAMESPACE}.{namespace}")
    (output / f"{module}.lean").write_text("\n".join(definitions) + "\n")


def write_height(output, index, cutoff_groups, *, prefix="RationalAmplitude", weight_namespace="Weights",
                 prefactor_divisor=1, check="accepts"):
    first_height, last_height = HEIGHT_ENDPOINTS[index : index + 2]
    radius, all_costs = heights(first_height, last_height)
    costs = all_costs[1:]
    height_number = f"Height{index:03}"
    height_name = height_number if prefix == "RationalAmplitude" else f"{prefix}{height_number}"
    module = f"{prefix}{height_number}"
    source = [
        f"import {prefix}Weights",
        "",
        "set_option maxRecDepth 50000",
        "set_option maxHeartbeats 0",
        f"namespace {NAMESPACE}.{height_name}",
        "",
        f"def costs : List Nat := {natural_list(costs)}",
        f"theorem cost_count : costs.length = {DEGREE} := by decide +kernel",
        "",
        "def boxes : List (ScalarBox × List Nat) := [",
    ]
    for first_cutoff, last_cutoff, factors in cutoff_groups:
        isolated = isolated_box(last_height, first_cutoff)
        tick = prefactor_tick(radius, last_cutoff, isolated, prefactor_divisor)
        dot = sum(a * b for a, b in zip(costs, factors))
        fixed_radius = radius * S
        assert fixed_radius.denominator == 1
        source.append(
            f"  (⟨{first_height}, {last_height}, {first_cutoff}, {last_cutoff}, "
            f"{int(fixed_radius)}, {tick}, {dot}⟩, {weight_namespace}.at{first_cutoff}),"
        )
    source[-1] = source[-1].removesuffix(",")
    source.extend([
        "]",
        "",
        f"theorem scalarAccepted : boxes.all (fun (box, factors) => box.{check} costs factors) = true := by",
        "  decide +kernel",
        "",
        f"end {NAMESPACE}.{height_name}",
    ])
    (output / f"{module}.lean").write_text("\n".join(source) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, default=len(HEIGHT_ENDPOINTS) - 1)
    options = parser.parse_args()
    if not 0 <= options.start < options.stop < len(HEIGHT_ENDPOINTS):
        parser.error("require 0 <= start < stop <= number of height intervals")
    options.output.mkdir(parents=True, exist_ok=True)
    cutoff_groups = groups()
    write_weights(options.output, cutoff_groups)
    for index in range(options.start, options.stop):
        write_height(options.output, index, cutoff_groups)


if __name__ == "__main__":
    main()

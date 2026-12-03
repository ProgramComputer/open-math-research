"""Reify short exact degree transitions for the common height coefficients."""

import argparse
from pathlib import Path

from check_rational import DEGREE, HEIGHT_ENDPOINTS, heights
from generate_reified_amplitude import NAMESPACE, natural_list


def dyadic_literal(term):
    mantissa, exponent = term
    return f"⟨{mantissa}, ({exponent} : Int)⟩"


def state_literal(state, keep_poisson):
    lattice, tail_power, terms = state
    poisson = ", ".join(map(dyadic_literal, terms)) if keep_poisson else ""
    return f"⟨{natural_list(lattice)}, {tail_power}, [{poisson}]⟩"


def write_height_blocks(output, index, block_size, links, scalar_prefix="RationalAmplitude",
                        *, height=None, max_degree=DEGREE, trace_prefix="RationalAmplitude"):
    first_height, last_height = height if height is not None else HEIGHT_ENDPOINTS[index : index + 2]
    trace = {}
    _, costs = heights(first_height, last_height, trace)
    radius, ratios, tail, tail_ratio, final_factor = trace["parameters"]
    last_poisson = min(trace["last_poisson_degree"], max_degree)
    states = trace["states"]
    module = f"{trace_prefix}Height{index:03}Trace"
    namespace = f"Height{index:03}Trace" if trace_prefix == "RationalAmplitude" else module
    source = [
        "import RationalAmplitudeHeightStep",
        "",
        "set_option maxRecDepth 50000",
        "set_option maxHeartbeats 0",
        f"namespace {NAMESPACE}.{namespace}",
        "",
        f"def inputs : HeightInputs := ⟨{radius}, {natural_list(ratios)}, {tail}, {tail_ratio}, {final_factor}⟩",
    ]
    block_starts = []
    degree = 2
    while degree <= max_degree:
        block_starts.append(degree)
        uses_poisson = degree <= last_poisson
        end = min(degree + block_size, last_poisson + 1 if uses_poisson else max_degree + 1)
        source.extend([
            f"def state{degree} : HeightState := {state_literal(states[degree], uses_poisson)}",
            f"def costs{degree} : List Nat := {natural_list(costs[degree:end])}",
        ])
        end_name = f"state{end}"
        if uses_poisson and end == last_poisson + 1:
            end_name += "WithPoisson"
            source.append(f"def {end_name} : HeightState := {state_literal(states[end], True)}")
        source.append(
            f"theorem step{degree} : inputs.advanceBlock {degree} {end-degree} "
            f"state{degree} = (costs{degree}, {end_name}) := by decide +kernel"
        )
        degree = end
    source.append(f"def state{max_degree+1} : HeightState := {state_literal(states[max_degree+1], False)}")
    q, q_half = trace["exponentials"]
    source.append(
        f"theorem initial : inputs.initialValid {first_height} {last_height} {costs[1]} "
        f"{dyadic_literal(q)} {dyadic_literal(q_half)} state2 = true := by decide +kernel"
    )
    if last_poisson > 1:
        source.append(f"theorem dropPoisson : state{last_poisson+1}WithPoisson.dropPoisson = "
                      f"state{last_poisson+1} := rfl")
    chain = ".done"
    for degree in reversed(block_starts):
        if degree == last_poisson + 1 and last_poisson > 1:
            chain = f".drop (.next step{degree} ({chain}))"
        else:
            chain = f".next step{degree} ({chain})"
    chunks = ", ".join(f"costs{degree}" for degree in block_starts)
    source.extend([
        f"theorem certifiedTrace : HeightTrace inputs 2 state2 ([{chunks}] : List (List Nat)).flatten := by",
        f"  exact {chain}",
    ])
    # Lean references are lexical. Place definitions before their checked transitions.
    definitions = [line for line in source if not line.startswith(("theorem ", "  exact "))]
    checks = [line for line in source if line.startswith(("theorem ", "  exact "))]
    source = definitions + checks + [f"end {NAMESPACE}.{namespace}"]
    (output / f"{module}.lean").write_text("\n".join(source) + "\n")

    if links:
        write_height_link(output, index, costs[1], block_starts, first_height, last_height, scalar_prefix)
    return costs[1], block_starts


def write_height_link(output, index, coefficient_one, block_starts, first, last, scalar_prefix):
    scalar = f"Height{index:03}" if scalar_prefix == "RationalAmplitude" else f"{scalar_prefix}Height{index:03}"
    module = f"{scalar_prefix}Height{index:03}"
    trace_module = f"RationalAmplitudeHeight{index:03}Trace"
    trace = f"Height{index:03}Trace"
    chunks = ", ".join(f"{trace}.costs{j}" for j in block_starts)
    source = [
        f"import {module}",
        f"import {trace_module}",
        "set_option maxRecDepth 50000",
        "set_option maxHeartbeats 0",
        f"namespace {NAMESPACE}.{scalar}Link",
        f"theorem costs_match : {scalar}.costs = {coefficient_one} :: ([{chunks}] : List (List Nat)).flatten := by",
        "  decide +kernel",
        f"theorem box_layout : {scalar}.boxes.all (fun (box, _) => ",
        f"    decide (box.radius = {trace}.inputs.radius ∧ box.firstHeight = {first} ∧ box.lastHeight = {last})) = true := by",
        "  decide +kernel",
        f"end {NAMESPACE}.{scalar}Link",
    ]
    (output / f"{module}Link.lean").write_text("\n".join(source) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, default=len(HEIGHT_ENDPOINTS) - 1)
    parser.add_argument("--block-size", type=int, default=8)
    parser.add_argument("--links", action="store_true", help="also emit scalar linkage modules")
    args = parser.parse_args()
    if not 0 <= args.start < args.stop < len(HEIGHT_ENDPOINTS):
        parser.error("require 0 <= start < stop <= number of height intervals")
    if args.block_size <= 0:
        parser.error("block size must be positive")
    args.output.mkdir(parents=True, exist_ok=True)
    for index in range(args.start, args.stop):
        write_height_blocks(args.output, index, args.block_size, args.links)


if __name__ == "__main__":
    main()

"""Reify the continuous lower-size aspect-thirteen contour budget."""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from pathlib import Path
import sys

TWO_CIRCLES = Path(__file__).resolve().parent.parent / "aspect-20/middle/two-circles"
sys.path.insert(0, str(TWO_CIRCLES))
from check_rational import PI_HI, PI_LO, S, ceil_div, heights, isolated_box, lower_log, prefactor_tick
from generate_height_blocks import write_height_blocks
from generate_reified_amplitude import NAMESPACE, natural_list

ROOT = (13, 76, 0, 200)


@dataclass(frozen=True)
class Leaf:
    box: tuple[int, int, int, int]
    radius: int
    tick: int
    log_bound: Fraction


@dataclass(frozen=True)
class Split:
    box: tuple[int, int, int, int]
    mode: str
    cut: int
    lower: "Leaf | Split"
    upper: "Leaf | Split"


@cache
def coefficient_data(lo, hi):
    trace = {}
    radius, costs = heights(lo, hi, trace)
    _, pole_radii, _, _, _ = trace["parameters"]
    return radius, costs, Fraction(pole_radii[1], S)


@cache
def radius_factors(first, last):
    current = S
    result = []
    for _ in range(1, last):
        current = ceil_div(current * (first + 3), first)
        result.append(S + current)
    return tuple(result)


@cache
def harmonic_prefix(last):
    return sum(Fraction(1, j) for j in range(2, last))


def scalar_box(box):
    a, b, lo, hi = box
    radius, costs, first_minor = coefficient_data(lo, hi)
    factors = radius_factors(a, b)
    amplitude = Fraction(sum(cost * factor for cost, factor in zip(costs[1:b], factors, strict=True)), S*S)
    gain = 1 + Fraction(3, a)
    if gain * first_minor < 1:
        principal = Fraction(107, 5) + 2 * harmonic_prefix(b)
        linear = gain * Fraction(costs[1], S)
        remaining = (radius / PI_LO)**2 / 4 * (
            gain**2 / (1 - gain * first_minor) + 1 / (1 - first_minor)
        )
        amplitude = min(amplitude, principal + linear + remaining)
    isolated = isolated_box(hi, a)
    tick = prefactor_tick(radius, b, isolated, divisor=2)
    g = Fraction(3) if isolated else Fraction(14, 5)
    size_floor = max(251, 1 + (Fraction(lo, 2) / PI_HI)**2)
    penalty = max(size_floor * lower_log(g, b), 13 * a * lower_log(g, a))
    return Leaf(box, int(radius * S), tick, Fraction(tick, 8) + amplitude - penalty)


def certify(box, leaves):
    candidate = scalar_box(box)
    if candidate.log_bound < -Fraction(13, 8):
        leaves.append(candidate)
        return candidate
    a, b, lo, hi = box
    if a < b and (b-a >= 2*(hi-lo) or hi-lo <= 1):
        m = (a+b)//2
        return Split(box, "cutoff", m, certify((a, m, lo, hi), leaves),
                     certify((m+1, b, lo, hi), leaves))
    if hi-lo > 1:
        m = (lo+hi)//2
        return Split(box, "height", m, certify((a, b, lo, m), leaves),
                     certify((a, b, m, hi), leaves))
    raise ValueError(f"Insufficient amplitude on {box}: {candidate.log_bound}")


def emit_height_traces(output, leaves):
    intervals = sorted({leaf.box[2:] for leaf in leaves})
    trace_data = {}
    for index, (lo, hi) in enumerate(intervals):
        max_degree = max(leaf.box[1]-1 for leaf in leaves if leaf.box[2:] == (lo, hi))
        c1, starts = write_height_blocks(output, index, 8, False, height=(lo, hi),
                                         max_degree=max_degree, trace_prefix="LowerAspect13")
        name = f"LowerAspect13Height{index:03}Trace"
        trace_data[lo, hi] = name, [f"{name}.costs{start}" for start in starts], c1
    return trace_data


def emit_leaves(output, leaves, trace_data, batch_size=12):
    batch_modules = []
    for start in range(0, len(leaves), batch_size):
        batch = leaves[start:start+batch_size]
        traces = sorted({trace_data[leaf.box[2:]][0] for leaf in batch})
        module = f"LowerAspect13BoxBatch{start//batch_size:03}"
        batch_modules.append(module)
        header = ["import LowerAspect13Box", *(f"import {name}" for name in traces)]
        header += ["", "set_option autoImplicit false", "set_option maxHeartbeats 0",
                   "set_option maxRecDepth 60000", f"namespace {NAMESPACE}.LowerBoxes", ""]
        body = []
        for i, leaf in enumerate(batch, start):
            a, b, lo, hi = leaf.box
            trace, chunks, c1 = trace_data[lo, hi]
            factors = natural_list(radius_factors(a, b))
            box = f"box{i:03}"
            weights = f"weights{i:03}"
            body.append(f"""private def {box} : ScalarBox := ⟨{lo},{hi},{a},{b},{leaf.radius},{leaf.tick},0⟩
private def {weights} : List ℕ := {factors}
private theorem checked{i:03} :
    lowerBoxChecks {box} {c1} ({c1} :: ([{", ".join(chunks)}] : List (List ℕ)).flatten) {weights}
      = true := by decide +kernel
theorem budget{i:03} (frequency : AllFrequencies) : LowerBoxBudget {a} {b} {lo} {hi} := by
  intro n k s hk hK hA hB hn ha hs hlo hhi hp
  exact lower_aspect13_leaf (box:={box}) (factors:={weights}) rfl {trace}.initial
    {trace}.certifiedTrace (by decide +kernel) checked{i:03}
    hk hK hA hB hn ha hs hlo hhi hp (by decide +kernel) (by decide +kernel) frequency
""")
        (output / f"{module}.lean").write_text("\n".join(header+body+[f"end {NAMESPACE}.LowerBoxes", ""]))
    return batch_modules


def emit_join(output, tree, leaves, modules):
    indices = {leaf.box: i for i, leaf in enumerate(leaves)}

    def proof(node, indent=4):
        if isinstance(node, Leaf):
            return f"(@LowerBoxes.budget{indices[node.box]:03} frequency)"
        a, b, lo, hi = node.box
        arguments = f"(a:={a}) (b:={b}) (lo:={lo}) (hi:={hi}) (m:={node.cut})"
        gap = " " * indent
        return (f"(@lower_box_split_{node.mode} {arguments}\n{gap}{proof(node.lower, indent+2)}"
                f"\n{gap}{proof(node.upper, indent+2)})")

    source = [*(f"import {module}" for module in modules), "",
              "set_option autoImplicit false", "set_option maxHeartbeats 0",
              "set_option maxRecDepth 60000", f"namespace {NAMESPACE}", "",
              "theorem lower_all_boxes (frequency : AllFrequencies) : LowerBoxBudget 13 76 0 200 := by",
              f"  exact {proof(tree)}", "", "#print axioms lower_all_boxes", f"end {NAMESPACE}", ""]
    (output / "LowerAspect13AllBoxes.lean").write_text("\n".join(source))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?")
    args = parser.parse_args()
    leaves = []
    tree = certify(ROOT, leaves)
    worst = max(leaf.log_bound for leaf in leaves)
    upper = -((-worst.numerator * 10**6) // worst.denominator)
    print(f"{len(leaves)} amplitude boxes, log bound ≤ {upper}/10^6")
    if args.output is not None:
        args.output.mkdir(parents=True, exist_ok=True)
        trace_data = emit_height_traces(args.output, leaves)
        modules = emit_leaves(args.output, leaves, trace_data)
        emit_join(args.output, tree, leaves, modules)


if __name__ == "__main__":
    main()

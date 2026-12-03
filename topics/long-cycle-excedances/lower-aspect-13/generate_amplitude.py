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

@dataclass(frozen=True)
class ContourRange:
    size_floor: int
    aspect: int
    harmonic_loss: Fraction
    root: tuple[int, int, int, int]
    prefix: str
    name: str
    use_conjugate_bound: bool = False


LOWER = ContourRange(251, 13, Fraction(9), (13, 76, 0, 200), "LowerAspect13", "lower")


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


def scalar_box(box, slab):
    a, b, lo, hi = box
    radius, costs, first_minor = coefficient_data(lo, hi)
    factors = radius_factors(a, b)
    amplitude = Fraction(sum(cost * factor for cost, factor in zip(costs[1:b], factors, strict=True)), S*S)
    gain = 1 + Fraction(3, a)
    if gain * first_minor < 1:
        principal = 2 * (Fraction(17, 10) + slab.harmonic_loss) + 2 * harmonic_prefix(b)
        if slab.use_conjugate_bound:
            prefix = harmonic_prefix(b)
            principal = 2 * (Fraction(1, 2) + slab.harmonic_loss) + prefix + min(prefix, radius/(2*PI_LO))
        linear = gain * Fraction(costs[1], S)
        remaining = (radius / PI_LO)**2 / 4 * (
            gain**2 / (1 - gain * first_minor) + 1 / (1 - first_minor)
        )
        amplitude = min(amplitude, principal + linear + remaining)
    isolated = isolated_box(hi, a)
    tick = prefactor_tick(radius, b, isolated, divisor=2)
    g = Fraction(3) if isolated else Fraction(14, 5)
    size_floor = max(slab.size_floor, 1 + (Fraction(lo, 2) / PI_HI)**2)
    penalty = max(size_floor * lower_log(g, b), slab.aspect * a * lower_log(g, a))
    return Leaf(box, int(radius * S), tick, Fraction(tick, 8) + amplitude - penalty)


def certify(box, leaves, slab):
    candidate = scalar_box(box, slab)
    if candidate.log_bound < -Fraction(13, 8):
        leaves.append(candidate)
        return candidate
    a, b, lo, hi = box
    if a < b and (b-a >= 2*(hi-lo) or hi-lo <= 1):
        m = (a+b)//2
        return Split(box, "cutoff", m, certify((a, m, lo, hi), leaves, slab),
                     certify((m+1, b, lo, hi), leaves, slab))
    if hi-lo > 1:
        m = (lo+hi)//2
        return Split(box, "height", m, certify((a, b, lo, m), leaves, slab),
                     certify((a, b, m, hi), leaves, slab))
    raise ValueError(f"Insufficient amplitude on {box}: {candidate.log_bound}")


def emit_height_traces(output, leaves, slab):
    intervals = sorted({leaf.box[2:] for leaf in leaves})
    trace_data = {}
    for index, (lo, hi) in enumerate(intervals):
        max_degree = max(leaf.box[1]-1 for leaf in leaves if leaf.box[2:] == (lo, hi))
        c1, starts = write_height_blocks(output, index, 8, False, height=(lo, hi),
                                         max_degree=max_degree, trace_prefix=slab.prefix)
        name = f"{slab.prefix}Height{index:03}Trace"
        trace_data[lo, hi] = name, [f"{name}.costs{start}" for start in starts], c1
    return trace_data


def emit_leaves(output, leaves, trace_data, slab, batch_size=12):
    legacy = slab == LOWER
    namespace = "LowerBoxes" if legacy else f"{slab.prefix}Boxes"
    params = f"{slab.size_floor} {slab.aspect} ({slab.harmonic_loss}:ℚ)"
    box_checks = "lowerBoxChecks" if legacy else f"contourBoxChecks {params}"
    box_budget = "LowerBoxBudget" if legacy else f"ContourBoxBudget {params}"
    leaf_lemma = "lower_aspect13_leaf" if legacy else "contour_box_leaf"
    k_intro = " hK" if legacy else ""
    k_bound = "hK" if legacy else "(by omega)"
    batch_modules = []
    for start in range(0, len(leaves), batch_size):
        batch = leaves[start:start+batch_size]
        traces = sorted({trace_data[leaf.box[2:]][0] for leaf in batch})
        module = f"{slab.prefix}BoxBatch{start//batch_size:03}"
        batch_modules.append(module)
        header = ["import LowerAspect13Box", *(f"import {name}" for name in traces)]
        header += ["", "set_option autoImplicit false", "set_option maxHeartbeats 0",
                   "set_option maxRecDepth 60000", f"namespace {NAMESPACE}.{namespace}", ""]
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
    {box_checks} {box} {c1} ({c1} :: ([{", ".join(chunks)}] : List (List ℕ)).flatten) {weights}
      = true := by decide +kernel
theorem budget{i:03} (frequency : AllFrequencies) : {box_budget} {a} {b} {lo} {hi} := by
  intro n k s hk{k_intro} hA hB hn ha hs hlo hhi hp
  exact {leaf_lemma} (box:={box}) (factors:={weights}) rfl {trace}.initial
    {trace}.certifiedTrace (by decide +kernel) checked{i:03}
    hk {k_bound} hA hB hn ha hs hlo hhi hp (by decide +kernel) (by decide +kernel) frequency
""")
        (output / f"{module}.lean").write_text("\n".join(header+body+[f"end {NAMESPACE}.{namespace}", ""]))
    return batch_modules


def emit_join(output, tree, leaves, modules, slab):
    legacy = slab == LOWER
    namespace = "LowerBoxes" if legacy else f"{slab.prefix}Boxes"
    params = f"{slab.size_floor} {slab.aspect} ({slab.harmonic_loss}:ℚ)"
    box_budget = "LowerBoxBudget" if legacy else f"ContourBoxBudget {params}"
    split = "lower_box_split" if legacy else "contour_box_split"
    split_params = "" if legacy else (f"(sizeFloor:={slab.size_floor}) "
        f"(aspect:={slab.aspect}) (loss:=({slab.harmonic_loss}:ℚ)) ")
    indices = {leaf.box: i for i, leaf in enumerate(leaves)}

    def proof(node, indent=4):
        if isinstance(node, Leaf):
            return f"(@{namespace}.budget{indices[node.box]:03} frequency)"
        a, b, lo, hi = node.box
        arguments = f"(a:={a}) (b:={b}) (lo:={lo}) (hi:={hi}) (m:={node.cut})"
        gap = " " * indent
        return (f"(@{split}_{node.mode} {split_params}{arguments}\n{gap}{proof(node.lower, indent+2)}"
                f"\n{gap}{proof(node.upper, indent+2)})")

    source = [*(f"import {module}" for module in modules), "",
              "set_option autoImplicit false", "set_option maxHeartbeats 0",
              "set_option maxRecDepth 60000", f"namespace {NAMESPACE}", "",
              f"theorem {slab.name}_all_boxes (frequency : AllFrequencies) : {box_budget} {' '.join(map(str, slab.root))} := by",
              f"  exact {proof(tree)}", "", f"#print axioms {slab.name}_all_boxes", f"end {NAMESPACE}", ""]
    (output / f"{slab.prefix}AllBoxes.lean").write_text("\n".join(source))


def generate(slab, output=None):
    leaves = []
    tree = certify(slab.root, leaves, slab)
    worst = max(leaf.log_bound for leaf in leaves)
    upper = -((-worst.numerator * 10**6) // worst.denominator)
    print(f"{len(leaves)} amplitude boxes, log bound ≤ {upper}/10^6")
    if output is not None:
        output.mkdir(parents=True, exist_ok=True)
        trace_data = emit_height_traces(output, leaves, slab)
        modules = emit_leaves(output, leaves, trace_data, slab)
        emit_join(output, tree, leaves, modules, slab)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?")
    args = parser.parse_args()
    generate(LOWER, args.output)


if __name__ == "__main__":
    main()

"""Reify the pinned occupation result rows as small Lean arithmetic certificates."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
import json
from math import ceil, factorial, floor, isqrt
from pathlib import Path

SCALE = 10**10
FIRST_OMITTED = 33
POLES = tuple(range(2 - FIRST_OMITTED, FIRST_OMITTED, 2))
COSTS = ("principal", "far_value", "regular_jump", "marked_cutoff", "cutoff_atoms")
REGIONS = {"first_boundary": 1, "three_to_four": 4, "large_cutoff": 14, "finite_high_angle": 127}


def degree_mass(b, cutoff):
    if b == 4:
        return Q(1)
    if b <= 8:
        return 1 / (Q(b - 1, 4) - Q(1, cutoff)) - Q(4, b) + (
            Q(1, 4 * cutoff) if b == 8 else 0
        )
    return (Q(1, 4) + Q(1, cutoff)) / (2 * factorial((b - 1) // 4))


def reify(row, cached=False, split=False):
    lower, upper = Q(row["lower_aspect"]), Q(row["upper_aspect"])
    cutoff, cap = row["min_cutoff"], row["max_cutoff"] or 0
    min_angle = row["min_k_sin"]
    exponent = min(16, (cutoff - 1) // 2)
    load = max(Q(6, 5), lower * min_angle**2 / cap) if min_angle else Q(6, 5)
    angle_floor = Q(row["k_sin_floor"])
    if row["region"] == "physical_angle":
        angle = angle_floor
        assert 0 < angle and (angle <= min_angle or angle**2 * upper <= load * cutoff)
    else:
        angle = max(Q(min_angle), Q(isqrt(floor(SCALE**2 * load * cutoff / upper)), SCALE))
    assert exponent == row["kernel_exponent"]
    assert load == Q(row["load_floor"]) and angle == angle_floor
    last = floor(5 * (upper - 1 + Q(1, cutoff)))

    @cache
    def radial(pole, length):
        base = 1 + (pole * pole - 1) * load * length / (2 * exponent * upper)
        return Q(ceil(SCALE * base**(-exponent)), SCALE)

    tail = 2 * FIRST_OMITTED**3 * radial(FIRST_OMITTED, 1 - Q(1, cutoff))
    linear_rows, exponential_rows = [], []
    for a in range(1, FIRST_OMITTED, 2):
        linear = [0] * 4
        for b in range(4, last + 1):
            length = max(Q(1), Q(b - 1, 4)) - Q(1, cutoff)
            gap = tail / 2 + sum(radial(p, length) / abs(p - a) for p in POLES if p != a)
            linear.append(ceil(SCALE * degree_mass(b, cutoff) * gap / angle))
        product = [SCALE]
        for b in range(1, last + 1):
            denominator = b * SCALE
            numerator = sum(j * linear[j] * product[b - j] for j in range(4, b + 1))
            product.append((numerator + denominator - 1) // denominator)
        linear_rows.append(linear)
        exponential_rows.append(product)
    head_costs = []
    if split:
        first = 1 - Q(1, cutoff)
        marked = floor(5 * (upper - 2 + Q(1, cutoff)))
        probability = Q(4, 7) if cutoff >= 100 else Q(59, 100) if cutoff >= 22 else Q(61, 100)

        def regular(x):
            return Q(1, 2 * factorial(floor(x))) if x >= 2 else 1 / x

        for a, coeffs in zip(range(1, FIRST_OMITTED, 2), exponential_rows, strict=True):
            @cache
            def gap(length):
                return tail / 2 + sum(radial(p, length) / abs(p - a) for p in POLES if p != a)

            first_gap = gap(first)
            atom = max(upper / load * first_gap * (first_gap / angle)**(h - 1) / factorial(h)
                       for h in range(floor(lower), floor(upper) + 1))
            v = [Q(0), Q(0), Q(0), Q(0), 2 * radial(a, Q(1)) * atom]
            for b, q in enumerate(coeffs):
                mass = Q(2 * q, SCALE)
                residual = max(Q(1), lower - Q(b, 4))
                prob = max(probability, 1 / residual)
                power = radial(a, residual if b else upper)
                if a == 1 and b:
                    v[0] += mass * prob
                if a > 1:
                    v[1] += mass * a * power * prob
                v[2] += mass * regular(residual) * power / angle
                if b <= marked:
                    forced = max(Q(1), lower - 1 - Q(b, 4))
                    v[3] += (mass * radial(a, Q(1)) * regular(forced)
                             * gap(forced - Q(1, cutoff)) / angle**2)
            head_costs.append(v)
    cache_rows = []
    if cached or split:
        first = 1 - Q(1, cutoff)
        lengths = [first, Q(1), upper]
        for b in range(last + 1):
            lengths.extend((max(Q(1), Q(max(0, b - 1), 4)) - Q(1, cutoff),
                            max(Q(1), lower - Q(b, 4)),
                            max(Q(1), lower - 1 - Q(b, 4)) - Q(1, cutoff)))
        cache_rows = [[int(SCALE * radial(p, length)) for p in range(1, FIRST_OMITTED+1, 2)]
                      for length in lengths]
    return (lower, upper, cutoff, cap, min_angle, angle), linear_rows, exponential_rows, cache_rows, head_costs


def array(rows):
    return "#[\n" + ",\n".join(
        "  #[" + ",\n    ".join(
            ", ".join(map(str, row[i:i+12])) for i in range(0, len(row), 12)
        ) + "]"
        for row in rows
    ) + "\n]"


def emit(index, row, output, cached=False, split=False):
    parameters, linear, exponent, kernel, heads = reify(row, cached, split)
    costs = [row["costs_in_scale_units"][key] for key in COSTS]
    margin = row["margin_floor_millionths"]
    assert margin > 0
    namespace = f"OpenMathResearch.LongCycleExcedances.OccupationCertificate.Row{index:03d}"
    path = output / f"OccupationSlab{index:03d}.lean"
    if split:
        source = "OccupationSplitArithmetic"
        vectors = ",\n  ".join("⟨" + ", ".join(map(str, costs)) + "⟩" for costs in heads)
        kernel_source = f"\ndef kernel : Array (Array ℕ) := {array(kernel)}\n\ndef heads : Array (Costs ℚ) := #[\n  {vectors}\n]\n"
        builder = f"""  certificateOfSplitChecks slab kernel linear q heads caps {margin}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    linear_table recurrence_table head_table (by decide +kernel) (by decide +kernel)"""
    elif cached:
        source = "OccupationFastArithmetic"
        kernel_source = f"\ndef kernel : Array (Array ℕ) := {array(kernel)}\n"
        builder = f"""  certificateOfCachedChecks slab kernel linear q caps {margin}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)"""
    else:
        source = "OccupationCertificate"
        kernel_source = ""
        builder = f"""  certificateOfChecks slab linear q caps {margin}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)"""
    checks = ""
    if split:
        centers = tuple(range(1, FIRST_OMITTED, 2))
        checks += ("private theorem center_keys : centers = [" +
                   ", ".join(map(str, centers)) + "] := by decide +kernel\n")
        for tag, expression, generic in (
            ("linear", "cachedLinearCheckAt slab kernel {a} linear[{i}]! = true",
             "cachedLinearCheckAt slab kernel a linear[a/2]! = true"),
            ("recurrence", "recurrenceCheck slab linear[{i}]! q[{i}]! = true",
             "recurrenceCheck slab linear[a/2]! q[a/2]! = true"),
            ("head", "sameCosts (cachedHeadCosts slab kernel {a} q[{i}]!) heads[{i}]!",
             "sameCosts (cachedHeadCosts slab kernel a q[a/2]!) heads[a/2]!"),
        ):
            for i, a in enumerate(centers):
                expr = expression.format(i=i, a=a)
                checks += f"private theorem {tag}_{a:02d} : {expr} := by decide +kernel\n"
            checks += f"""private theorem {tag}_table : ∀ a ∈ centers, {generic} := by
  intro a ha
  rw [center_keys] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with {" | ".join("rfl" for _ in centers)}
  all_goals first {" ".join(f"| exact {tag}_{a:02d}" for a in centers)}

"""
    operations = "\nset_option Elab.async false" if split else ""
    path.write_text(f"""import {source}

set_option maxHeartbeats 0
set_option maxRecDepth 60000{operations}

namespace {namespace}

def slab : Slab := ⟨{", ".join(map(str, parameters))}⟩

def linear : Array (Array ℕ) := {array(linear)}

def q : Array (Array ℕ) := {array(exponent)}
{kernel_source}
def caps : Costs ℕ := ⟨{", ".join(map(str, costs))}⟩

{checks}def certificate : SlabCertificate slab :=
{builder}

#print axioms certificate
end {namespace}
""")


def packed_entry(index):
    return f"⟨Row{index:03d}.slab, Row{index:03d}.certificate⟩"


def emit_dispatcher(rows, output, group):
    namespace = "OpenMathResearch.LongCycleExcedances.OccupationCertificate"
    if group == "high":
        module, indices = "OccupationHighAngleSlabs", range(19, 146)
    elif group == "cutoff200":
        module, indices = "OccupationCutoff200Slabs", range(146, 155)
    else:
        module, indices = "OccupationWholeBandSlabs", range(19)
    imports = "\n".join(f"import OccupationSlab{i:03d}" for i in indices)
    if group == "high":
        cases = []
        for lo in range(4, 20):
            entries = [packed_entry(i) for i in indices if Q(rows[i]["lower_aspect"]) == lo]
            assert entries
            cases.append(f"  | {lo} => [\n      " + ",\n      ".join(entries) + "]")
        lookup = "private def selection : ℕ → List PackedSlab\n" + "\n".join(cases) + "\n  | _ => []"
        proofs = """private theorem checked : highCheck (fun j => metadata (selection j)) = true := by decide +kernel

theorem high_angle_certificate {n k a : ℕ} (hn : 251 ≤ n) (hN : n ≤ 999) (hk : 0 < k)
    (hl : 4 ≤ aspect n k) (hu : aspect n k ≤ 20)
    (ha : (if aspect n k < 7 then 7 else 5) ≤ a) : HasCertificate (aspect n k) k a :=
  high_angle_of_check checked hn hN hk hl hu ha

#print axioms high_angle_certificate"""
    elif group == "cutoff200":
        entries = ",\n  ".join(map(packed_entry, indices))
        lookup = f"private def selection : List PackedSlab := [\n  {entries}\n]"
        proofs = """private theorem checked : bandCheck 6 15 200 (metadata selection) = true := by decide +kernel

theorem cutoff_200_certificate {n k a : ℕ} (hk : 200 ≤ k)
    (hl : 6 ≤ aspect n k) (hu : aspect n k ≤ 15) : HasCertificate (aspect n k) k a :=
  band_of_check checked (by decide) hk hl hu

#print axioms cutoff_200_certificate"""
    else:
        entries = ",\n  ".join(map(packed_entry, indices))
        lookup = f"private def selection : List PackedSlab := [\n  {entries}\n]"
        proofs = """private theorem boundaryChecked : boundaryCheck (metadata selection) = true := by decide +kernel

private theorem smallChecked : smallCheck (metadata selection) = true := by decide +kernel

private theorem largeChecked : bandCheck 4 18 250 (metadata selection) = true := by decide +kernel

theorem boundary_certificate {n k a : ℕ} (hn : 251 ≤ n) (he : n+1=3*k) :
    HasCertificate (aspect n k) k a :=
  boundary_of_check boundaryChecked hn he

theorem three_four_certificate {n k a : ℕ} (hn : 251 ≤ n) (hk : 0 < k)
    (hl : 3 ≤ aspect n k) (hu : aspect n k ≤ 4) : HasCertificate (aspect n k) k a :=
  three_four_of_check smallChecked hn hk hl hu

theorem large_cutoff_certificate {n k a : ℕ} (hk : 250 ≤ k)
    (hl : 4 ≤ aspect n k) (hu : aspect n k ≤ 18) : HasCertificate (aspect n k) k a :=
  band_of_check largeChecked (by decide) hk hl hu

#print axioms boundary_certificate
#print axioms three_four_certificate
#print axioms large_cutoff_certificate"""
    (output / f"{module}.lean").write_text(f"""import OccupationDispatch
{imports}

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

namespace {namespace}

{lookup}

{proofs}
end {namespace}
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--start", type=int, default=0, help="first emitted row, zero-based")
    parser.add_argument("--stop", type=int, default=146, help="one past the last emitted row")
    parser.add_argument("--supplemental", type=Path, help="separately pinned cutoff-200 fixture")
    parser.add_argument("--adaptive", type=Path, help="separately pinned adaptive-cutoff fixture")
    parser.add_argument("--physical", type=Path, help="separately pinned physical-angle fixture")
    parser.add_argument("--physical-higher", type=Path, help="higher-size physical-angle fixture")
    parser.add_argument("--physical-upper", type=Path, help="upper-size physical-angle fixture")
    parser.add_argument("--cached", action="store_true",
                        help="emit the kernel-verified shared radial lookups")
    parser.add_argument("--split", action="store_true",
                        help="verify each distinguished pole separately")
    parser.add_argument("--split-from", type=int, help="use separate heads from this row index")
    parser.add_argument("--dispatch", choices=("whole", "high", "both", "cutoff200"),
                        help="also emit the indexed slab dispatch modules")
    args = parser.parse_args()
    data = json.loads(args.fixture.read_text())
    rows = dict(enumerate(data["slabs"]))
    assert data["scale"] == SCALE and Counter(row["region"] for row in rows.values()) == REGIONS
    if args.supplemental:
        extra = json.loads(args.supplemental.read_text())
        assert extra["scale"] == SCALE and len(extra["slabs"]) == 9
        for lower, row in enumerate(extra["slabs"], start=6):
            assert row["region"] == "supplemental_cutoff_200"
            assert Q(row["lower_aspect"]) == lower and Q(row["upper_aspect"]) == lower + 1
            assert row["min_cutoff"] == 200
        rows.update(enumerate(extra["slabs"], start=146))
    if args.adaptive:
        extra = json.loads(args.adaptive.read_text())
        assert extra["scale"] == SCALE and len(extra["slabs"]) == 14
        for lower, row in enumerate(extra["slabs"], start=4):
            assert row["region"] == "adaptive_cutoff"
            assert Q(row["lower_aspect"]) == lower and Q(row["upper_aspect"]) == lower + 1
            assert row["max_cutoff"] is None and row["min_k_sin"] == 0
        rows.update(enumerate(extra["slabs"], start=155))
    if args.physical:
        extra = json.loads(args.physical.read_text())
        assert extra["scale"] == SCALE and len(extra["slabs"]) == 18
        assert all(row["region"] == "physical_angle" for row in extra["slabs"])
        rows.update(enumerate(extra["slabs"], start=169))
    if args.physical_higher:
        extra = json.loads(args.physical_higher.read_text())
        assert extra["scale"] == SCALE and len(extra["slabs"]) == 3
        for lower, row in enumerate(extra["slabs"], start=15):
            assert row["region"] == "physical_angle"
            assert Q(row["lower_aspect"]) == lower and Q(row["upper_aspect"]) == lower + 1
        rows.update(enumerate(extra["slabs"], start=187))
    if args.physical_upper:
        extra = json.loads(args.physical_upper.read_text())
        assert extra["scale"] == SCALE and len(extra["slabs"]) == 3
        for lower, row in zip((16, 17, 17), extra["slabs"], strict=True):
            assert row["region"] == "physical_angle"
            assert Q(row["lower_aspect"]) == lower and Q(row["upper_aspect"]) == lower + 1
        rows.update(enumerate(extra["slabs"], start=190))
    if not (0 <= args.start < args.stop and all(i in rows for i in range(args.start, args.stop))):
        parser.error("the requested span includes rows without a supplied fixture")
    args.output.mkdir(parents=True, exist_ok=True)
    for i in range(args.start, args.stop):
        split = args.split or (args.split_from is not None and args.split_from <= i)
        emit(i, rows[i], args.output, args.cached, split)
    selectors = ("whole", "high") if args.dispatch == "both" else (args.dispatch,)
    if args.dispatch == "cutoff200" and not args.supplemental:
        parser.error("the cutoff-200 selector requires its supplementary fixture")
    for group in selectors:
        if group:
            emit_dispatcher(rows, args.output, group)


if __name__ == "__main__":
    main()

"""Emit kernel certificates for one complete, authenticated cutoff ledger."""
import argparse
from collections import defaultdict
import gzip
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parents[1] / "intermediate/witness-ledger/shards"
SOURCE = runpy.run_path(str(HERE.parent / "packed-shard/generate-packed-shard.py"))
STREAM_SHA = "8f8115d4f203840560dd74f7cf12654d0bca00561c8ff473f27ed6af3f20a73e"
OPTIONS = """set_option maxRecDepth 20000
set_option exponentiation.threshold 65536
set_option maxHeartbeats 0
"""
OPENS = """open OpenMathResearch.LongCycleExcedances OpenMathResearch.LongCycleExcedances.PackedShard
open OpenMathResearch.LongCycleExcedances.TruncatedRows
"""


def read_cutoff(cutoff):
    manifest = json.loads((ARCHIVE / "manifest.json").read_bytes())
    expected = next(row for row in manifest["thresholds"] if row["k"] == cutoff)
    stream = sha256()
    selected = bytearray()
    rows = defaultdict(list)
    for shard in manifest["shards"]:
        path = ARCHIVE / shard["file"]
        packed = path.read_bytes()
        if sha256(packed).hexdigest() != shard["gzip_sha256"]:
            raise ValueError(f"Unexpected compressed input {path.name}")
        raw = gzip.decompress(packed)
        stream.update(raw)
        for line in raw.splitlines(keepends=True):
            n, k, *gap = map(int, line.split(b","))
            if k == cutoff:
                rows[n].append(gap)
                selected.extend(line)
    if stream.hexdigest() != STREAM_SHA or sha256(selected).hexdigest() != expected["sha256"]:
        raise ValueError("Unexpected archive or cutoff digest")
    if len(selected) != expected["bytes"] or sum(map(len, rows.values())) != expected["gaps"]:
        raise ValueError("Unexpected cutoff extent")
    print(f"Cutoff {cutoff}, {expected['gaps']} archived gaps, "
          f"{4 * expected['gaps']} signs, sha256={expected['sha256']}", flush=True)
    return rows


def rounded_rows(k, width, last):
    weights = SOURCE["ordinary_eulerian"](k - 1)[:width]
    encode, decode = SOURCE["encode"], SOURCE["decode"]
    rows = [[0] * width] * k + [[encode(w) for w in weights] + [0] * (width - len(weights))]
    for n in range(k, last):
        p = list(map(decode, rows[n]))
        r = list(map(decode, rows[n + 1 - k]))
        choose = comb(n, k - 1)
        row = [p[0]]
        for i in range(1, width):
            convolution = sum(weights[j] * r[i - 1 - j] for j in range(min(i, len(weights))))
            row.append((i + 1) * p[i] + max(n - i, 0) * p[i - 1] + choose * convolution)
        rows.append(list(map(encode, row)))
    return weights, rows


def lookup(lo, hi):
    if hi == lo + 1:
        return f"row{lo}"
    mid = (lo + hi) // 2
    return f"if n < {mid} then ({lookup(lo, mid)}) else ({lookup(mid, hi)})"


def endpoint_passes(row, n, width, p, bits, sign, bounds):
    denominator = 1 << bits
    if 2 * p > denominator:
        return False
    value = absolute_sum = 0
    for coefficient in reversed(row[:width]):
        value = coefficient - ((p * value) >> bits)
        absolute_sum = coefficient - ((-p * absolute_sum) >> bits)
    margin = sign * value - 2 + ((-absolute_sum) >> 36)
    if margin <= 0:
        return False
    key = n, width
    if key not in bounds:
        bounds[key] = (width + 1)**n, (width + 2)**n
    u, v = bounds[key]
    level = max(bits - max(1, p.bit_length()), 0)
    if 2 * v <= u << level and (2 * u) >> (level * width) < margin:
        return True
    difference = denominator * u - p * v
    return (difference > 0 and denominator * u * u * p**width
            < (margin * difference) << (width * bits))


def prefix_schedule(archive, rows, width, choices=(16, 24, 32, 40, 50)):
    """Suggest certificate widths. Lean repeats all selected sign checks."""
    choices = [w for w in choices if 0 < w < width] + [width]
    bounds = {}
    schedule = {}
    decode = SOURCE["decode"]
    for n, gaps in sorted(archive.items()):
        old = list(map(decode, rows[n]))
        successor = list(map(decode, rows[n+1]))
        for j, a, ae, b, be in gaps:
            s = 1 if j % 2 else -1
            points = ((old, n, a, ae, s), (old, n, b, be, -s),
                      (successor, n+1, a, ae, -s), (successor, n+1, b, be, -s))
            for w in choices:
                if all(endpoint_passes(row, size, w, p, bits, sign, bounds)
                       for row, size, p, bits, sign in points):
                    schedule[n, j] = w
                    break
            else:
                raise ValueError(f"No checked prefix up to {width} at lower size {n}, rank {j}")
    return schedule


def endpoint_groups(archive, limit):
    group = []
    for n, gaps in sorted(archive.items()):
        if group and (not limit or len(group) + len(gaps) > limit):
            yield group
            group = []
        group.extend((n, *record) for record in gaps)
    if group:
        yield group


def packed_radix_schedule(k, last, width, weights, rows):
    decode = SOURCE["decode"]
    weight_bits = max(weights).bit_length()
    packed = 0
    for n in range(k, last):
        lag = rows[n+1-k]
        bits = weight_bits + max(map(decode, lag)).bit_length() + width.bit_length()
        if bits >= 1 << 16:
            raise ValueError(f"Radix width exceeds 16-bit storage at size {n}")
        packed |= bits << (16*(n-k))
    return packed


def write(output, k, width, block, adaptive=False, gap_block=0, packed_recurrence=False,
          *, selected_archive=None, module_prefix="LedgerCutoff", width_choices=None, high_widths=None):
    archive = read_cutoff(k) if selected_archive is None else selected_archive
    last = max(archive) + 1
    weights, rows = rounded_rows(k, width, last)
    if high_widths is not None and (not adaptive or set(high_widths) !=
            {(n,g[0]) for n,gaps in archive.items() for g in gaps} or
            not all(1 <= w <= width for w in high_widths.values()) or last > 16384):
        raise ValueError("The high-size certificate needs one admissible prefix per rank")
    prefix_checker = "highLedgerGapPrefix" if high_widths is not None else "packedLedgerGapPrefix"
    prefix_module = "HighSizeLedgerGaps" if high_widths is not None else "AdaptiveLedgerPrefix"
    widths = None
    if adaptive:
        widths = high_widths
        if widths is None:
            widths = (prefix_schedule(archive, rows, width) if width_choices is None else
                      prefix_schedule(archive, rows, width, width_choices))
        width = max(widths.values())
        mean_width = sum(widths.values()) / len(widths)
        print(f"Using at most {width} coefficients, mean gap width {mean_width:.2f}", flush=True)
        weights = weights[:width]
        rows = [row[:width] for row in rows]
    output.mkdir(parents=True)
    prefix = f"{module_prefix}{k}"
    namespace = f"RepositoryQuotientAudit.{prefix}"
    hashes = []
    plan = []

    def module(name, imports, body, *axioms):
        source = "".join(f"import {item}\n" for item in imports)
        source += f"\n{OPTIONS}\nnamespace {namespace}\n{OPENS}\n{body}\n"
        source += "".join(f"#print axioms {item}\n" for item in axioms)
        source += f"end {namespace}\n"
        path = output / (name + ".lean")
        raw = source.encode()
        path.write_bytes(raw)
        hashes.append(f"{sha256(raw).hexdigest()}  {path.name}\n")
        plan.append((name, axioms))

    data = prefix + "Data"
    packed = [sum(word << (64*i) for i, word in enumerate(row)) for row in rows]
    storage = "\n".join(f"private def row{n} : ℕ := {packed[n]:#x}" for n in range(k, last + 1))
    data_imports = ["RepositoryCompactRows", "PackedRowsParameterized"]
    data_axioms = ["ledgerSeed", "ledgerWeightAgrees"]
    step_backend = ""
    step_check = "ledgerStep"
    step_readout = "List.all_eq_true.mp checks n hmem"
    if packed_recurrence:
        data_imports.append("PackedRecurrenceCheck")
        data_axioms.append("ledgerPackedStep_sound")
        radix = packed_radix_schedule(k, last, width, weights, rows)
        step_backend = f"""private def radixSchedule : ℕ := {radix:#x}
private def radixBits (n : ℕ) : ℕ := (radixSchedule >>> (16 * (n-{k}))) % (1 <<< 16)
def ledgerPackedStep (n : ℕ) : Bool :=
  packedRecurrenceCheck {k} n ledgerWidth (radixBits n) ledgerWeights
    (ledgerRow n) (ledgerRow (n+1-{k})) (ledgerRow (n+1))
theorem ledgerPackedStep_sound (n : ℕ) (h : ledgerPackedStep n = true) : ledgerStep n = true :=
  packedRecurrenceCheck_sound {k} n ledgerWidth (radixBits n) ledgerWeights _ _ _ h
"""
        step_check = "ledgerPackedStep"
        step_readout = "ledgerPackedStep_sound n (List.all_eq_true.mp checks n hmem)"
    module(data, data_imports, f"""
{storage}
def ledgerWidth : ℕ := {width}
def ledgerWeights : List ℕ := {weights}
private def packedValue (n : ℕ) : ℕ := {lookup(k, last + 1)}
def ledgerRow (n : ℕ) : List ℕ :=
  if n < {k} ∨ {last} < n then [] else unpackWordRow ledgerWidth (packedValue n)
theorem ledgerRow_short (n : ℕ) (h : n < {k}) : ledgerRow n = [] := if_pos (Or.inl h)
theorem ledgerRow_length (n : ℕ) : (ledgerRow n).length ≤ ledgerWidth := by
  unfold ledgerRow
  split
  · exact Nat.zero_le _
  · rw [length_unpackWordRow]
def ledgerStep (n : ℕ) : Bool :=
  rowCheck ledgerWidth (roundedStepValue {k} n ledgerWeights
    (ledgerRow n) (ledgerRow (n+1-{k}))) (ledgerRow (n+1))
{step_backend}theorem ledgerSeed : rowCheck ledgerWidth (readWeight ledgerWeights) (ledgerRow {k}) = true := by decide
theorem ledgerWeightAgrees (i : ℕ) (hi : i < ledgerWidth) :
    readWeight ledgerWeights i = compactCycleWeight {k} i := by
  have h : ∀ i : Fin ledgerWidth, readWeight ledgerWeights i = compactCycleWeight {k} i := by decide
  exact h ⟨i, hi⟩
""", *data_axioms)
    steps = []
    step_tactic = "decide +kernel" if adaptive else "decide"
    for lo in range(k, last, block):
        hi = min(lo + block, last)
        name = prefix + f"Steps{lo:04}"
        theorem = f"ledgerSteps{lo}"
        steps.append((name, theorem, hi))
        module(name, [data], f"""
private theorem checks : ((List.range {hi-lo}).map (fun i => {lo}+i)).all {step_check} = true := by {step_tactic}
theorem {theorem} (n : ℕ) (lo : {lo} ≤ n) (hi : n < {hi}) : ledgerStep n = true := by
  have hmem : n ∈ (List.range {hi-lo}).map (fun i => {lo}+i) :=
    List.mem_map.mpr ⟨n-{lo}, List.mem_range.mpr (by omega), by omega⟩
  exact {step_readout}
""", theorem)

    endpoint_checks = []
    for group in endpoint_groups(archive, gap_block if adaptive else 0):
        n = group[0][0]
        gap_defs = [f"⟨{size}, {k}, {rank}, ⟨{a}, {ab}⟩, ⟨{b}, {bb}⟩⟩"
                    for size, rank, a, ab, b, bb in group]
        name = prefix + f"Gaps{n}"
        endpoint_checks.append((name, n))
        if widths is None:
            entries = ",\n".join("  " + gap for gap in gap_defs)
            module(name, [data, "RepositoryLedgerGapSigns"], f"""
open WitnessLedger

def ledgerGaps{n} : List Gap := [
{entries}]
theorem ledgerChecks{n} :
    (ledgerGaps{n}).all (fun g =>
      decide (g.k = {k} ∧ g.n + 1 ≤ {last}) && packedLedgerGap ledgerRow g) = true := by decide
""", f"ledgerChecks{n}")
        else:
            entries = ",\n".join(f"  ({gap}, {widths[size, rank]})"
                                  for gap, (size, rank, *_) in zip(gap_defs, group))
            module(name, [data, prefix_module], f"""
open WitnessLedger

def ledgerTasks{n} : List (Gap × ℕ) := [
{entries}]
theorem ledgerChecks{n} :
    (ledgerTasks{n}).all (fun p =>
      decide (p.1.k = {k} ∧ p.1.n + 1 ≤ {last}) &&
        {prefix_checker} ledgerRow p.2 p.1) = true := by {step_tactic}
""", f"ledgerChecks{n}")

    proof = "".join(f"  by_cases h{hi} : n < {hi}\n  · exact {theorem} n (by omega) h{hi}\n"
                    for _, theorem, hi in steps[:-1])
    proof += f"  exact {steps[-1][1]} n (by omega) hi"
    joined = " ++ ".join(f"ledgerGaps{n}" for _, n in endpoint_checks)
    checks = ", ".join(f"ledgerChecks{n}" for _, n in endpoint_checks)
    gap_list = f"def ledgerGaps : List Gap := {joined}"
    checked_list = "ledgerGaps"
    checker = f"fun g =>\n      decide (g.k = {k} ∧ g.n + 1 ≤ {last}) && packedLedgerGap ledgerRow g"
    checked_entry, membership = "g", "hg"
    readout = "original_ledger_gap_of_check (by decide) ledgerRow g"
    projection_match = ""
    projection_facts = ""
    if widths is not None:
        joined = " ++ ".join(f"ledgerTasks{n}" for _, n in endpoint_checks)
        gap_list = (f"def ledgerTasks : List (Gap × ℕ) := {joined}\n\n"
                    "def ledgerGaps : List Gap := ledgerTasks.map Prod.fst")
        checked_list = "ledgerTasks"
        checker = (f"fun p =>\n      decide (p.1.k = {k} ∧ p.1.n + 1 ≤ {last}) &&\n"
                   f"        {prefix_checker} ledgerRow p.2 p.1")
        projection_match = ("  obtain ⟨⟨g', width⟩, hm, he⟩ := List.mem_map.mp hg\n"
                            "  change g' = g at he\n  subst g'\n")
        projection_facts = f"  change g.k = {k} at hcutoff\n  change g.n + 1 ≤ {last} at hn\n"
        checked_entry, membership = "(g, width)", "hm"
        theorem = ("original_high_ledger_gap_prefix" if high_widths is not None else
                   "original_ledger_gap_of_prefix_check")
        readout = f"{theorem} (by decide) ledgerRow width g"
    combined_checks = (f"exact {checks}" if len(endpoint_checks) == 1 else
                       f"simp only [{checked_list}, List.all_append, {checks}, Bool.and_self]")
    module(prefix + "Original", [name for name, *_ in steps + endpoint_checks], f"""
open WitnessLedger

private theorem allSteps (n : ℕ) (lo : {k} ≤ n) (hi : n < {last}) : ledgerStep n = true := by
{proof}

{gap_list}

theorem ledgerOriginalSigns (g : Gap) (hg : g ∈ ledgerGaps) :
    g.k = {k} ∧
    originalLedgerSign g.k g.n g.a (ledgerOldSign g.rank) ∧
    originalLedgerSign g.k g.n g.b (-(ledgerOldSign g.rank)) ∧
    originalLedgerSign g.k (g.n+1) g.a (-(ledgerOldSign g.rank)) ∧
    originalLedgerSign g.k (g.n+1) g.b (-(ledgerOldSign g.rank)) := by
{projection_match}  have hall : {checked_list}.all ({checker}) = true := by
    {combined_checks}
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall {checked_entry} {membership})
  obtain ⟨hcutoff, hn⟩ := of_decide_eq_true h.1
{projection_facts}  refine ⟨hcutoff, ?_⟩
  rw [hcutoff]
  apply {readout} (by omega) _ h.2
  intro m hm i hi
  exact packedRows_sound {k} ledgerWidth {last} (by decide) ledgerRow ledgerWeights
    (compactCycleWeight {k}) ledgerWeightAgrees ledgerRow_short ledgerSeed allSteps m (by omega)
    i (hi.trans_le (ledgerRow_length m))
""", "ledgerOriginalSigns")
    (output / "SHA256SUMS").write_text("".join(hashes))
    (output / "plan.json").write_text(json.dumps(plan) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cutoff", type=int, default=13)
    parser.add_argument("--width", type=int, default=60)
    parser.add_argument("--block", type=int, default=12)
    parser.add_argument("--adaptive-prefix", action="store_true")
    parser.add_argument("--gap-block", type=int, default=0,
                        help="target gaps per module, keeping each lower size intact")
    parser.add_argument("--packed-recurrence", action="store_true")
    args = parser.parse_args()
    if args.width < 1 or args.block < 1:
        parser.error("width and block must be positive")
    if args.gap_block < 0 or (args.gap_block and not args.adaptive_prefix):
        parser.error("a positive gap block is available only for adaptive prefixes")
    write(args.output, args.cutoff, args.width, args.block,
          args.adaptive_prefix, args.gap_block, args.packed_recurrence)

import PackedConvolutionSound
import PackedRowsParameterized
import FastPackedPoint

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.PackedShard
open IntegerSign TruncatedRows Finset

private theorem read_decode_row (row : List ℕ) (j : ℕ) :
    readWord (row.map decodeFast) j = readCount row j := by
  change ((row.map decodeFast)[j]?).getD 0 = decode 48 (row[j]?.getD 0)
  rw [List.getElem?_map]
  cases row[j]? <;> simp [decodeFast_eq, decode]

private theorem convolution_readback (bits w : ℕ) (weights lag : List ℕ)
    (bounded : w * (maxDigit weights * maxDigit (lag.map decodeFast)) < 2^bits)
    {i : ℕ} (hi : i < w) :
    readWord (unpackConvolution bits w weights (lag.map decodeFast)) i =
      shortSum (fun j => readWeight weights j * readCount lag (i-j))
        (min (i+1) weights.length) := by
  unfold readWord at ⊢
  rw [unpackConvolution_spec bounded hi, shortSum_eq]
  have heq : ∑ j ∈ range (i+1), (weights[j]?).getD 0 * ((lag.map decodeFast)[i-j]?).getD 0 =
        ∑ j ∈ range (i+1), readWeight weights j * readCount lag (i-j) := by
    apply sum_congr rfl
    intro j _
    rw [← read_decode_row]
    rfl
  rw [heq]
  symm
  apply sum_subset
  · intro j hj
    exact mem_range.mpr <| (mem_range.mp hj).trans_le (min_le_left ..)
  · intro j hj hnot
    have hin := mem_range.mp hj
    have hgap : ¬ j < min (i+1) weights.length := fun h => hnot (mem_range.mpr h)
    have htail : weights.length ≤ j := by omega
    unfold readWeight readWord
    rw [List.getElem?_eq_none htail, Option.getD_none, zero_mul]

/-- Simple executable backend for the rounded-row test. A single radix
multiplication supplies the entire lag convolution. -/
def packedRecurrenceValue (n choice : ℕ) (prior conv : List ℕ) : ℕ → ℕ
  | 0 => decodeFast (readWord prior 0)
  | i+1 => (i+2)*decodeFast (readWord prior (i+1)) + (n-(i+1))*decodeFast (readWord prior i) +
      choice * readWord conv i

def packedRecurrenceCheck (k n w bits : ℕ) (weights prior lag stored : List ℕ) : Bool :=
  let decoded := lag.map decodeFast
  let conv := unpackConvolution bits w weights decoded
  decide (w * (maxDigit weights * maxDigit decoded) < (1 <<< bits)) &&
    rowCheck w (packedRecurrenceValue n (Nat.fast_choose n (k-1)) prior conv) stored

theorem packedRecurrenceCheck_sound (k n w bits : ℕ) (weights prior lag stored : List ℕ)
    (verified : packedRecurrenceCheck k n w bits weights prior lag stored = true) :
    rowCheck w (roundedStepValue k n weights prior lag) stored = true := by
  obtain ⟨hcarry, hrow⟩ := Bool.and_eq_true_iff.mp verified
  have bound := of_decide_eq_true hcarry
  simp only [Nat.shiftLeft_eq, Nat.one_mul] at bound
  apply List.all_eq_true.mpr
  intro i hi
  have equal : roundedStepValue k n weights prior lag i =
      packedRecurrenceValue n (Nat.fast_choose n (k-1)) prior
        (unpackConvolution bits w weights (lag.map decodeFast)) i := by
    cases i with
    | zero => simp [roundedStepValue, packedRecurrenceValue, decodeFast_eq, readCount]
    | succ i =>
      have hi' := mem_range.mp hi
      have hconv := convolution_readback bits w weights lag bound (show i < w by omega)
      simp only [roundedStepValue, packedRecurrenceValue, decodeFast_eq, hconv, readCount]
  rw [equal]
  exact List.all_eq_true.mp hrow i hi

#print axioms packedRecurrenceCheck_sound
end OpenMathResearch.LongCycleExcedances.PackedShard

import PackedRowCore
import RowWordStorage

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.PackedShard
open Finset TruncatedRows

theorem length_unpackWordRow (w row : ℕ) : (unpackWordRow w row).length = w := by
  induction w generalizing row with
  | zero => rfl
  | succ w ih => simp [unpackWordRow, ih]

/-- Read exact Eulerian weights; beyond the stored prefix their value is zero. -/
def readWeight (weights : List ℕ) (j : ℕ) : ℕ := readWord weights j

def roundedStepValue (k n : ℕ) (weights prior lag : List ℕ) : ℕ → ℕ
  | 0 => readCount prior 0
  | i + 1 =>
      (i + 2) * readCount prior (i+1) + (n-(i+1)) * readCount prior i +
        Nat.fast_choose n (k-1) *
          shortSum (fun j => readWeight weights j * readCount lag (i-j))
            (min (i+1) weights.length)

def rowCheck (w : ℕ) (values : ℕ → ℕ) (row : List ℕ) : Bool :=
  (List.range w).all fun i => wordOK (values i) (readWord row i)

theorem rowCheck_sound {w : ℕ} {values : ℕ → ℕ} {row : List ℕ}
    (h : rowCheck w values row = true) {i : ℕ} (hi : i < w) :
    readCount row i = chop 48 (values i) :=
  wordOK_sound (List.all_eq_true.mp h i (List.mem_range.mpr hi))

private theorem readWeight_zero {weights : List ℕ} {j : ℕ} (hj : weights.length ≤ j) :
    readWeight weights j = 0 := by
  unfold readWeight readWord
  rw [List.getElem?_eq_none hj]
  rfl

theorem roundedStepValue_eq {k n w i : ℕ} {a p r : ℕ → ℕ} {weights prior lag : List ℕ}
    (hi : i < w) (ha : ∀ j, j < w → readWeight weights j = a j)
    (hp : ∀ j, j < w → readCount prior j = p j)
    (hr : ∀ j, j < w → readCount lag j = r j) :
    roundedStepValue k n weights prior lag i = positiveStep k n a p r i := by
  cases i with
  | zero => simpa [roundedStepValue, positiveStep] using hp 0 hi
  | succ i =>
      have hi' : i < w := by omega
      simp only [roundedStepValue, positiveStep, hp (i+1) hi, hp i hi', shortSum_eq]
      rw [Nat.fast_choose, ← Nat.choose_eq_descFactorial_div_factorial]
      have hsum : (∑ j ∈ range (min (i+1) weights.length),
          readWeight weights j * readCount lag (i-j)) =
          ∑ j ∈ range (i+1), a j * r (i-j) := by
        have hsub : range (min (i+1) weights.length) ⊆ range (i+1) := by
          intro j hj
          exact mem_range.mpr ((mem_range.mp hj).trans_le (min_le_left ..))
        calc
          _ = ∑ j ∈ range (i+1), readWeight weights j * readCount lag (i-j) := by
            apply sum_subset hsub
            intro j hj hnot
            have hlt := mem_range.mp hj
            have hout : ¬ j < min (i+1) weights.length := fun h => hnot (mem_range.mpr h)
            rw [readWeight_zero (by omega), zero_mul]
          _ = _ := by
            apply sum_congr rfl
            intro j hj
            have hlt := mem_range.mp hj
            rw [ha j (by omega), hr (i-j) (by omega)]
      rw [hsum]

/-- The seed and an unbroken chain of integer row tests identify every
used packed prefix with the rounded original recurrence. -/
theorem packedRows_sound (k w limit : ℕ) (hk : 0 < k) (table : ℕ → List ℕ)
    (weights : List ℕ) (a : ℕ → ℕ)
    (ha : ∀ j, j < w → readWeight weights j = a j)
    (hshort : ∀ n, n < k → table n = [])
    (hseed : rowCheck w (readWeight weights) (table k) = true)
    (hstep : ∀ n, k ≤ n → n < limit →
      rowCheck w (roundedStepValue k n weights (table n) (table (n+1-k))) (table (n+1)) = true) :
    ∀ n, n ≤ limit → ∀ i, i < w →
      readCount (table n) i = lowerRows 48 k hk a n i := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn i hi
      by_cases hshorter : n < k
      · rw [hshort n hshorter, lowerRows_short hk hshorter]
        simp [readCount, readWord, decode]
      by_cases hcutoff : n = k
      · subst n
        rw [rowCheck_sound hseed hi, lowerRows_seed hk, ha _ hi]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [rowCheck_sound (hstep m (by omega) (by omega)) hi,
        lowerRows_succ hk (by omega),
        roundedStepValue_eq hi ha (ih m (by omega) (by omega)) (ih (m+1-k) (by omega) (by omega))]

#print axioms length_unpackWordRow
#print axioms rowCheck_sound
#print axioms roundedStepValue_eq
#print axioms packedRows_sound
end OpenMathResearch.LongCycleExcedances.PackedShard

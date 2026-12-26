import DerivRows

noncomputable section
namespace CellAverage
open Finset

variable {n : ℕ} {f : RowFn}

theorem row_expand (hf : RowDegree n f) (w : ℕ → ℝ) :
    ∑ i ∈ range (n+1), f (entry i) * w i = f w := by
  have h {p : Poly} (hp : Degree n p) :
      ∑ i ∈ range (n+1), p (fun a _ => entry i a)*w i = p (fun a _ => w a) := by
    induction hp with
    | zero => simp
    | step i j c ij _ ih =>
      simp only [add_mul,sum_add_distrib,ih]
      congr 1
      rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
      · simp [entry]
      intro r _ ne
      simp [entry,Ne.symm ne]
  exact h hf.rowX

def segmentSum (u : ℕ → ℝ) (m : ℕ) := ∑ i ∈ range (m+1), u i

theorem segment_next (u : ℕ → ℝ) (i : ℕ) :
    segmentSum u (i+1) = segmentSum u i + u (i+1) := sum_range_succ u (i+1)

theorem preserve_interval (u : ℕ → ℝ) {a b : ℝ} (hn : 6 ≤ n)
    (init : ∀ i, 5 ≤ i → i ≤ 6 → a ≤ segmentSum u i ∧ segmentSum u i ≤ b)
    (step : ∀ i, 6 ≤ i → i < n → ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ u (i+1) = -(z*u i)) :
    a ≤ segmentSum u n ∧ segmentSum u n ≤ b := by
  have h (i : ℕ) (hi : 5 ≤ i) (lo : i ≤ n) :
      a ≤ segmentSum u i ∧ segmentSum u i ≤ b := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases small : i ≤ 6
      · exact init i hi small
      obtain _ | j := i
      · omega
      obtain _ | j := j
      · omega
      obtain ⟨z,z0,z1,eq⟩ := step (j+1) (by omega) (by omega)
      have t := ih j (by omega) (by omega) (by omega)
      have s := ih (j+1) (by omega) (by omega) (by omega)
      have eq' : segmentSum u (j+1+1) = (1-z)*segmentSum u (j+1) + z * segmentSum u j := by
        rw [segment_next,eq,segment_next u j];ring
      rw [eq']
      constructor
      · linarith only [mul_le_mul_of_nonneg_left t.1 z0,mul_le_mul_of_nonneg_left s.1 (sub_nonneg.mpr z1)]
      linarith only [mul_le_mul_of_nonneg_left t.2 z0,mul_le_mul_of_nonneg_left s.2 (sub_nonneg.mpr z1)]
  exact h n (by omega) le_rfl

end CellAverage

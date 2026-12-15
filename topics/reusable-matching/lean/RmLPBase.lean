import RmAv

noncomputable section
namespace Reuse

variable {n : ℕ}

/-- A use at s with duration d.val + 1 is still busy at the later slot t. -/
def tail (p : Fin (n+1) → ℝ) (s t : Fin n) : ℝ :=
  ∑ d, p d * (if s < t ∧ t.val ≤ s.val + d.val then 1 else 0)

/-- Expected busy mass at t, including any use starting at t. -/
def load (p : Fin (n+1) → ℝ) (x : Fin n → ℝ) (t : Fin n) : ℝ :=
  x t + ∑ s, x s * tail p s t

theorem tail_nonneg (p : Fin (n+1) → ℝ) (pn : ∀ d, 0 ≤ p d) (s t : Fin n) :
    0 ≤ tail p s t := by
  apply Finset.sum_nonneg
  intro d _
  exact mul_nonneg (pn d) (by split <;> norm_num)

theorem load_mono (p : Fin (n+1) → ℝ) (x h : Fin n → ℝ)
    (pn : ∀ d, 0 ≤ p d) (le : ∀ t, x t ≤ h t) (t : Fin n) :
    load p x t ≤ load p h t :=
  add_le_add (le t) (Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (le s) (tail_nonneg p pn s t))

end Reuse

import RmLPBase

noncomputable section
namespace Reuse

variable {n : ℕ}

private def massBefore (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ s, if s.val < k then x s else 0

private theorem massBefore_succ (x : Fin n → ℝ) (t : Fin n) :
    massBefore x (t.val + 1) = x t + massBefore x t.val := by
  have splitTerm (s : Fin n) :
      (if s.val < t.val + 1 then x s else 0) =
      (if t = s then x s else 0) + (if s.val < t.val then x s else 0) := by
    by_cases h : t = s
    · simp [h]
    by_cases hlt : s.val < t.val
    · simp [h, hlt, show s.val < t.val + 1 by omega]
    · simp [h, hlt, show ¬ s.val < t.val + 1 by omega]
  simp only [massBefore, splitTerm, Finset.sum_add_distrib]
  simp

/-- A use before t is either busy at t or started before the cutoff t - d.
The latter contributions are averages of earlier cumulative masses. -/
private theorem massBefore_load (p : Fin (n+1) → ℝ) (ps : ∑ d, p d = 1)
    (x : Fin n → ℝ) (t : Fin n) :
    massBefore x (t.val + 1) = load p x t + ∑ d, p d * massBefore x (t.val - d.val) := by
  rw [massBefore_succ, load, add_assoc]
  apply congrArg (x t + ·)
  simp only [massBefore, tail, Finset.mul_sum]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ d, p d * (if s.val < t.val then x s else 0) := by
      rw [← Finset.sum_mul, ps, one_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : s < t
      · by_cases hd : t.val ≤ s.val + d.val
        · simp [h, hd, show s.val < t.val by omega,
            show ¬ s.val < t.val - d.val by omega, mul_comm]
        · simp [h, hd, show s.val < t.val by omega, show s.val < t.val - d.val by omega]
      · simp [h, show ¬ s.val < t.val by omega, show ¬ s.val < t.val - d.val by omega]

/-- A nonnegative scan saturating the load on the comparator's support has
at least the comparator's cumulative mass. The comparison works on every prefix. -/
theorem scan_bound (p : Fin (n+1) → ℝ) (x h : Fin n → ℝ)
    (pn : ∀ d, 0 ≤ p d) (ps : ∑ d, p d = 1)
    (xn : ∀ t, 0 ≤ x t) (hn : ∀ t, 0 ≤ h t)
    (hf : ∀ t, load p h t ≤ 1)
    (xf : ∀ t, h t ≠ 0 → load p x t = 1) :
    ∑ t, h t ≤ ∑ t, x t := by
  have dom (k : ℕ) (hk : k ≤ n) : massBefore h k ≤ massBefore x k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => simp [massBefore]
      | succ k =>
        let t : Fin n := ⟨k, hk⟩
        change massBefore h (t.val + 1) ≤ massBefore x (t.val + 1)
        rcases (hn t).eq_or_lt with z | pos
        · rw [massBefore_succ, massBefore_succ, ← z]
          exact add_le_add (xn t) (ih t.val (Nat.lt_succ_self _) t.isLt.le)
        · rw [massBefore_load p ps, massBefore_load p ps, xf t pos.ne']
          refine add_le_add (hf t) (Finset.sum_le_sum fun d _ => ?_)
          exact mul_le_mul_of_nonneg_left (ih _ (by dsimp [t]; omega) (by omega)) (pn d)
  simpa [massBefore, Fin.isLt] using dom n le_rfl

end Reuse

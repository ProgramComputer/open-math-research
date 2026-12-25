import KOrder
import KBase

/-!
# Attainment and stabilization

The first moment bounds every feasible radius by the number of stages.
We can thus take a single supremum over all finite histories. If this value
is positive, the exclusion lemma in `finish` forces some history to attain it.
Zero padding then preserves the same optimum at every greater history length.
-/

noncomputable section

namespace Threshold
open Polynomial Finset

private lemma iterate_X (r : ℝ) (j : ℕ) :
    (T r)^[j] X = X - C ((j : ℝ) * r⁻¹) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, T, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, Nat.cast_succ, add_mul, one_mul, map_add, sub_add_eq_sub_sub]

private lemma cell_X_mul {r : ℝ} (hr : 0 < r) (i j : ℕ) :
    cell r i j X * r = (i : ℝ) * r - j := by
  rw [cell, iterate_X, eval_sub, eval_X, eval_C, sub_mul, mul_assoc, inv_mul_cancel₀ hr.ne',
    mul_one]

/-- Each entry of the first moment, multiplied by `r`, is `i*r - j ≥ r - s`.
Its weighted average is zero, so `r ≤ s` (Ketcheson, Theorem 4.3.1). -/
lemma Feasible.le_stages {s k p : ℕ} {r : ℝ} (h : Feasible s k p r) (hr : 0 < r)
    (hp : 1 ≤ p) : r ≤ s := by
  obtain ⟨w, hw, h1, hm⟩ := h
  apply sub_nonpos.mp
  calc
    r - s = (∑ a, w a) * (r - s) := by rw [h1, one_mul]
    _ ≤ (∑ a, w a * cell r (a.1.val + 1) a.2.val X) * r := by
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun a _ => ?_
      rw [mul_assoc, cell_X_mul hr]
      apply mul_le_mul_of_nonneg_left _ (hw a)
      apply sub_le_sub
      · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hr.le)
      · exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp a.2.isLt)
    _ = 0 := by rw [hm X (by rw [natDegree_X]; exact hp), eval_X, zero_mul]

/-- Move each weight to the identical lag and stage in the larger history.
All additional lags receive weight zero. -/
lemma Feasible.pad {s k k' p : ℕ} {r : ℝ} (h : Feasible s k p r) (hkk' : k ≤ k') :
    Feasible s k' p r := by
  obtain ⟨w, hw, h1, hm⟩ := h
  let e : Fin k × Fin (s + 1) → Fin k' × Fin (s + 1) :=
    fun a => (a.1.castLE hkk', a.2)
  refine ⟨fun b => ∑ a, if e a = b then w a else 0, ?_, ?_, ?_⟩
  · intro b
    refine sum_nonneg fun a _ => ?_
    split
    · exact hw a
    · exact le_rfl
  · rw [sum_comm]
    simpa using h1
  · intro f hf
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simpa [e] using hm f hf

/-- All positive radii attainable with some finite history, together with zero. -/
private def radii (s p : ℕ) : Set ℝ :=
  insert 0 {r : ℝ | 0 < r ∧ ∃ k : ℕ, Feasible s k p r}

private lemma radii_bounded (s p : ℕ) (hp : 1 ≤ p) : BddAbove (radii s p) := by
  refine ⟨s, ?_⟩
  intro t ht
  rcases Set.mem_insert_iff.mp ht with rfl | ⟨ht, k, hk⟩
  · exact Nat.cast_nonneg _
  · exact hk.le_stages ht hp

/-- A history reaching a global upper bound has that value as its LP optimum. -/
private lemma R_eq_of_reaches {s k p : ℕ} {r : ℝ} (hu : r ∈ upperBounds (radii s p))
    (hit : r = 0 ∨ 0 < r ∧ Feasible s k p r) : R s k p = r := by
  apply IsGreatest.csSup_eq
  constructor
  · rcases hit with hz | ⟨hr, hf⟩
    · exact Set.mem_insert_iff.mpr (.inl hz)
    · exact Set.mem_insert_iff.mpr (.inr ⟨hr, (lp_iff_feasible hr).mpr hf⟩)
  · intro t ht
    apply hu
    rcases Set.mem_insert_iff.mp ht with hz | ⟨ht, hlp⟩
    · exact Set.mem_insert_iff.mpr (.inl hz)
    · exact Set.mem_insert_iff.mpr (.inr ⟨ht, k, (lp_iff_feasible ht).mp hlp⟩)

/-- An interval immediately below any unattainable positive radius contains
no feasible radii. For odd orders this exclusion implies Conjecture 4.5.1. -/
theorem finish
    (block : ∀ (s p : ℕ) (r : ℝ), 0 < r → Odd p → (∀ k : ℕ, ¬ Feasible s k p r) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, r - δ < t → t ≤ r → ∀ k : ℕ, ¬ Feasible s k p t) :
    Claim := by
  intro s n _
  let p := 2 * n + 1
  let r := sSup (radii s p)
  have hzero : 0 ∈ radii s p := Set.mem_insert _ _
  have hne : (radii s p).Nonempty := ⟨0, hzero⟩
  have hu : r ∈ upperBounds (radii s p) :=
    (isLUB_csSup hne (radii_bounded s p (Nat.le_add_left 1 (2 * n)))).1
  suffices ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → R s k p = r by
    obtain ⟨k₀, hk₀, h⟩ := this
    exact ⟨k₀, hk₀, fun k hk => (h k hk).trans (h k₀ le_rfl).symm⟩
  rcases (show 0 ≤ r from hu hzero).eq_or_lt with hz | hr
  · exact ⟨1, le_rfl, fun _ _ => R_eq_of_reaches hu (.inl hz.symm)⟩
  have hit : ∃ k : ℕ, Feasible s k p r := by
    by_contra h
    obtain ⟨δ, hδ, hb⟩ := block s p r hr (odd_two_mul_add_one n) (not_exists.mp h)
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hne
      (show max 0 (r - δ) < r from max_lt hr (sub_lt_self r hδ))
    obtain ⟨ht0, htδ⟩ := max_lt_iff.mp hlt
    have htr : t ≤ r := hu ht
    rcases Set.mem_insert_iff.mp ht with hz | ⟨_, k, hf⟩
    · exact ht0.ne' hz
    · exact hb t htδ htr k hf
  obtain ⟨k, hk⟩ := hit
  refine ⟨max 1 k, le_max_left _ _, fun l hl => ?_⟩
  exact R_eq_of_reaches hu (.inr ⟨hr, hk.pad ((le_max_right _ _).trans hl)⟩)

end Threshold

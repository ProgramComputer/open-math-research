import BooleanLatticeFlux

open Finset
namespace OpenMathResearch.WeightedCycles

variable {ι : Type*} [DecidableEq ι]

/-- A prefix that has already crossed the threshold pays the full next weight.
Summing the positive-part increments over all orderings leaves only the endpoint. -/
theorem accepted_prefix_budget (u : Finset ι) (w : ι → ℝ) {k : ℝ}
    (hw : ∀ x ∈ u, 0 ≤ w x) (hk : 0 < k) :
    (∑ t ∈ u.powerset, if k ≤ t.sum w then
      (t.card.factorial : ℝ) * (((u \ t).card - 1).factorial : ℝ) *
        (u \ t).sum w else 0) ≤ u.card.factorial * max 0 (u.sum w - k) := by
  classical
  let f (s : Finset ι) := max 0 (s.sum w - k)
  let c (s : Finset ι) : ℝ := s.card.factorial * (((u \ s).card - 1).factorial : ℝ)
  have cost (t : Finset ι) (x : ι) (hx : x ∈ u \ t) :
      (if k ≤ t.sum w then w x else 0) ≤ f (insert x t) - f t := by
    have wx := hw x (mem_sdiff.mp hx).1
    simp only [f, sum_insert (mem_sdiff.mp hx).2]
    split_ifs with h
    · rw [max_eq_right (by linarith : 0 ≤ w x + t.sum w - k),
          max_eq_right (by linarith : 0 ≤ t.sum w - k)]
      linarith
    · rw [max_eq_left (by linarith : t.sum w - k ≤ 0), sub_zero]
      exact le_max_left _ _
  calc
    _ = ∑ t ∈ u.powerset, ∑ x ∈ u \ t, c t * (if k ≤ t.sum w then w x else 0) := by
      apply sum_congr rfl
      intro t _
      by_cases h : k ≤ t.sum w <;> simp [h, c, mul_sum]
    _ ≤ ∑ t ∈ u.powerset, ∑ x ∈ u \ t, c t * (f (insert x t) - f t) := by
      apply sum_le_sum
      intro t _
      apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (cost t x hx) (by dsimp [c]; positivity)
    _ = _ := by
      rw [show (∑ t ∈ u.powerset, ∑ x ∈ u \ t, c t * (f (insert x t) - f t)) =
          (u.card.factorial : ℝ) * (f u - f ∅) from factorial_flux u f]
      simp [f, max_eq_left (by linarith : -k ≤ 0)]

/-- An abstract marked-cycle recurrence suffices for the weighted bound. -/
theorem count_bound_of_recurrence (w : ι → ℝ) {k : ℝ} (hk : 0 < k)
    (C : Finset ι → ℕ) (empty : C ∅ = 1)
    (recurrence : ∀ s : Finset ι, s.card * C s =
      ∑ t ∈ s.powerset, if k ≤ t.sum w then t.card.factorial * C (s \ t) else 0)
    (s : Finset ι) (hw : ∀ x ∈ s, 0 ≤ w x) (hs : s.Nonempty) :
    k * (C s : ℝ) ≤ ((s.card - 1).factorial : ℝ) * s.sum w := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  have pos : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have cardFac : (s.card : ℝ) * ((s.card - 1).factorial : ℝ) = s.card.factorial := by
    have h := card_pos.mpr hs
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [hm]
    simp [Nat.factorial_succ]
  have countid := congrArg (fun n : ℕ => (n : ℝ)) (recurrence s)
  push_cast at countid
  have mass : 0 ≤ s.sum w := sum_nonneg hw
  let full (t : Finset ι) : ℝ := if t = s ∧ k ≤ s.sum w then k * s.card.factorial else 0
  let tail (t : Finset ι) : ℝ := if k ≤ t.sum w then
    (t.card.factorial : ℝ) * (((s \ t).card - 1).factorial : ℝ) * (s \ t).sum w else 0
  have separate (t : Finset ι) (ht : t ∈ s.powerset) :
      k * (if k ≤ t.sum w then (t.card.factorial : ℝ) * (C (s \ t) : ℝ) else 0) ≤
        full t + tail t := by
    by_cases good : k ≤ t.sum w
    · by_cases all : t = s
      · subst t
        simp [full, tail, good, empty]
      have tne : t.Nonempty := by
        by_contra! h
        simp [h] at good
        linarith
      have sub := mem_powerset.mp ht
      have rest : (s \ t).Nonempty := by
        rw [nonempty_iff_ne_empty]
        exact fun h => all (Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp h))
      have bound := ih (s \ t) (sdiff_ssubset sub tne)
        (fun x hx => hw x (mem_sdiff.mp hx).1) rest
      simp [full, tail, good, all]
      have mult := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (t.card.factorial : ℝ))
      linarith only [mult]
    · simp only [if_neg good, tail, mul_zero, add_zero]
      dsimp [full]
      split_ifs <;> positivity
  have fullTotal : ∑ t ∈ s.powerset, full t =
      if k ≤ s.sum w then k * s.card.factorial else 0 := by
    by_cases h : k ≤ s.sum w <;> simp [full, h]
  have finalBudget : (if k ≤ s.sum w then k * (s.card.factorial : ℝ) else 0) +
      s.card.factorial * max 0 (s.sum w - k) ≤ s.card.factorial * s.sum w := by
    split_ifs with h
    · rw [max_eq_right (by linarith)]
      linarith
    · rw [max_eq_left (by linarith), mul_zero, add_zero]
      exact mul_nonneg (by positivity) mass
  apply le_of_mul_le_mul_left (a := (s.card : ℝ)) _ pos
  calc
    _ = k * ((s.card : ℝ) * C s) := by ring
    _ = ∑ t ∈ s.powerset, k * (if k ≤ t.sum w then (t.card.factorial : ℝ) *
        (C (s \ t) : ℝ) else 0) := by rw [countid, mul_sum]
    _ ≤ ∑ t ∈ s.powerset, (full t + tail t) := sum_le_sum separate
    _ = (if k ≤ s.sum w then k * s.card.factorial else 0) + ∑ t ∈ s.powerset, tail t := by
      rw [sum_add_distrib, fullTotal]
    _ ≤ _ := (add_le_add_right (accepted_prefix_budget s w hw hk) _).trans finalBudget
    _ = _ := by rw [← mul_assoc, cardFac]

end OpenMathResearch.WeightedCycles

import BooleanLatticeFlux

open Finset
namespace OpenMathResearch.WeightedCycles

variable {ι : Type*} [DecidableEq ι]

/-- Lower prefix budget. A potential is constant until mass 2k and after total mass minus k. -/
theorem retained_prefix_budget (u : Finset ι) (w : ι → ℝ) {k : ℝ}
    (hw : ∀ x ∈ u, 0 ≤ w x ∧ w x ≤ k) (hk : 0 < k) :
    (u.card.factorial : ℝ) * max 0 (u.sum w - 3*k) ≤
      ∑ t ∈ u.powerset, if k ≤ t.sum w ∧ k ≤ (u \ t).sum w then
        (t.card.factorial : ℝ) * (((u \ t).card-1).factorial : ℝ) * (u \ t).sum w
        else 0 := by
  classical
  let f (s : Finset ι) := max 0 (min (s.sum w - 2*k) (u.sum w - 3*k))
  let c (t : Finset ι) : ℝ := t.card.factorial * (((u \ t).card - 1).factorial : ℝ)
  have step (t : Finset ι) (ht : t ∈ u.powerset) (x : ι) (hx : x ∈ u \ t) :
      f (insert x t) - f t ≤
        if k ≤ t.sum w ∧ k ≤ (u \ t).sum w then w x else 0 := by
    have wx := hw x (mem_sdiff.mp hx).1
    have parts := sum_sdiff (f := w) (mem_powerset.mp ht)
    simp only [f, sum_insert (mem_sdiff.mp hx).2]
    by_cases left : k ≤ t.sum w
    · by_cases right : k ≤ (u \ t).sum w
      · simp only [left, right, and_self, if_true]
        apply sub_le_iff_le_add.mpr
        apply max_le
        · linarith [le_max_left 0 (min (t.sum w - 2*k) (u.sum w - 3*k))]
        · have h : min (w x + t.sum w - 2*k) (u.sum w - 3*k) - w x ≤
              min (t.sum w - 2*k) (u.sum w - 3*k) := by
            apply le_min
            · linarith only [min_le_left (w x + t.sum w - 2*k) (u.sum w - 3*k)]
            · linarith only [wx.1, min_le_right (w x + t.sum w - 2*k) (u.sum w - 3*k)]
          linarith only [h, le_max_right 0 (min (t.sum w - 2*k) (u.sum w - 3*k))]
      · have a : u.sum w - 3*k ≤ t.sum w - 2*k := by linarith
        have b : u.sum w - 3*k ≤ w x + t.sum w - 2*k := by linarith
        simp [right, min_eq_right a, min_eq_right b]
    · have a : min (t.sum w - 2*k) (u.sum w - 3*k) ≤ 0 :=
        (min_le_left _ _).trans (by linarith)
      have b : min (w x + t.sum w - 2*k) (u.sum w - 3*k) ≤ 0 :=
        (min_le_left _ _).trans (by linarith)
      simp [left, max_eq_left a, max_eq_left b]
  have endpoints : f u - f ∅ = max 0 (u.sum w - 3*k) := by
    have h₁ : u.sum w - 3*k ≤ u.sum w - 2*k := by linarith
    have h₂ : min (0 - 2*k) (u.sum w - 3*k) ≤ 0 :=
      (min_le_left _ _).trans (by linarith)
    simp only [f, sum_empty, min_eq_right h₁, max_eq_left h₂, sub_zero]
  calc
    _ = ∑ t ∈ u.powerset, ∑ x ∈ u \ t, c t * (f (insert x t) - f t) := by
      rw [← endpoints]
      exact (factorial_flux u f).symm
    _ ≤ ∑ t ∈ u.powerset, ∑ x ∈ u \ t, c t *
        (if k ≤ t.sum w ∧ k ≤ (u \ t).sum w then w x else 0) := by
      apply sum_le_sum
      intro t ht
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (step t ht x hx)
        (by dsimp [c]; positivity)
    _ = _ := by
      apply sum_congr rfl
      intro t _
      by_cases h : k ≤ t.sum w ∧ k ≤ (u \ t).sum w <;> simp [h, c, mul_sum]

/-- A count with the marked-cycle recurrence also has a lower bound when the weights are capped. -/
theorem lower_count_of_recurrence (w : ι → ℝ) {k : ℝ} (hk : 0 < k)
    (C : Finset ι → ℕ) (empty : C ∅ = 1)
    (recurrence : ∀ s : Finset ι, s.card * C s =
      ∑ t ∈ s.powerset, if k ≤ t.sum w then t.card.factorial * C (s \ t) else 0)
    (s : Finset ι) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ k) (hs : k ≤ s.sum w) :
    ((s.card - 1).factorial : ℝ) * s.sum w ≤ 3*k * (C s : ℝ) := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  have ne : s.Nonempty := by
    by_contra! h
    simp [h] at hs
    linarith
  have pos : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  have cardFac : (s.card : ℝ) * ((s.card - 1).factorial : ℝ) = s.card.factorial := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (card_pos.mpr ne))
    rw [hm]
    simp [Nat.factorial_succ]
  have countid := congrArg (fun n : ℕ => (n : ℝ)) (recurrence s)
  push_cast at countid
  let full (t : Finset ι) : ℝ := if t = s then 3*k * s.card.factorial else 0
  let tail (t : Finset ι) : ℝ := if k ≤ t.sum w ∧ k ≤ (s \ t).sum w then
    (t.card.factorial : ℝ) * (((s \ t).card - 1).factorial : ℝ) * (s \ t).sum w else 0
  have separate (t : Finset ι) (ht : t ∈ s.powerset) :
      full t + tail t ≤ 3*k * (if k ≤ t.sum w then
        (t.card.factorial : ℝ) * (C (s \ t) : ℝ) else 0) := by
    by_cases all : t = s
    · subst t
      simp [full, tail, empty, hs, not_le.mpr hk]
    by_cases good : k ≤ t.sum w
    · by_cases rest : k ≤ (s \ t).sum w
      · have tne : t.Nonempty := by
          by_contra! h
          simp [h] at good
          linarith
        have bound := ih (s \ t) (sdiff_ssubset (mem_powerset.mp ht) tne)
          (fun x hx => hw x (mem_sdiff.mp hx).1) rest
        simp [full, tail, good, all, rest]
        have mult := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (t.card.factorial : ℝ))
        linarith only [mult]
      · simp [full, tail, all, good, rest]
        positivity
    · simp [full, tail, all, good]
  have fullTotal : ∑ t ∈ s.powerset, full t = 3*k * s.card.factorial := by simp [full]
  have base : (s.card.factorial : ℝ) * s.sum w ≤
      3*k * s.card.factorial + s.card.factorial * max 0 (s.sum w - 3*k) := by
    have inc := mul_le_mul_of_nonneg_left (le_max_right 0 (s.sum w - 3*k))
      (by positivity : 0 ≤ (s.card.factorial : ℝ))
    linarith only [inc]
  apply le_of_mul_le_mul_left (a := (s.card : ℝ)) _ pos
  calc
    _ = (s.card.factorial : ℝ) * s.sum w := by rw [← mul_assoc, cardFac]
    _ ≤ 3*k * s.card.factorial + ∑ t ∈ s.powerset, tail t :=
      base.trans (add_le_add_right (retained_prefix_budget s w hw hk) _)
    _ = ∑ t ∈ s.powerset, (full t + tail t) := by rw [sum_add_distrib, fullTotal]
    _ ≤ ∑ t ∈ s.powerset, 3*k * (if k ≤ t.sum w then (t.card.factorial : ℝ) *
          (C (s \ t) : ℝ) else 0) := sum_le_sum separate
    _ = 3*k * ((s.card : ℝ) * C s) := by rw [countid, mul_sum]
    _ = _ := by ring

end OpenMathResearch.WeightedCycles

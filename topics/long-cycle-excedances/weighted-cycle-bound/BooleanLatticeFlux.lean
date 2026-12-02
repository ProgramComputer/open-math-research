import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Finset
namespace OpenMathResearch.WeightedCycles

variable {ι : Type*} [DecidableEq ι]

/-- Count the edges of the subset lattice first by their initial, then by their final vertex. -/
theorem sum_insert_edges (u : Finset ι) (g : Finset ι → ι → ℝ) :
    (∑ t ∈ u.powerset, ∑ x ∈ u \ t, g (insert x t) x) =
      ∑ t ∈ u.powerset, ∑ x ∈ t, g t x := by
  classical
  have byPoint (x : ι) (hx : x ∈ u) :
      (∑ t ∈ u.powerset, if x ∈ t then 0 else g (insert x t) x) =
        ∑ t ∈ u.powerset, if x ∈ t then g t x else 0 := by
    conv_lhs => rw [← insert_erase hx, sum_powerset_insert (notMem_erase x u)]
    conv_rhs => rw [← insert_erase hx, sum_powerset_insert (notMem_erase x u)]
    have avoid (t : Finset ι) (ht : t ∈ (u.erase x).powerset) : x ∉ t :=
      notMem_mono (mem_powerset.mp ht) (notMem_erase x u)
    simp only [mem_insert, true_or, if_true, sum_const_zero, add_zero]
    rw [sum_congr rfl (fun t ht => if_neg (avoid t ht)),
      sum_congr rfl (fun t ht => if_neg (avoid t ht))]
    simp
  calc
    _ = ∑ t ∈ u.powerset, ∑ x ∈ u, if x ∈ t then 0 else g (insert x t) x := by
      apply sum_congr rfl
      intro t _
      calc
        _ = ∑ x ∈ u, if x ∉ t then g (insert x t) x else 0 := by
          rw [← sum_filter]
          congr 1
          ext x
          simp
        _ = _ := by
          apply sum_congr rfl
          intro x _
          by_cases hx : x ∈ t <;> simp [hx]
    _ = ∑ x ∈ u, ∑ t ∈ u.powerset, if x ∈ t then 0 else g (insert x t) x := sum_comm
    _ = ∑ x ∈ u, ∑ t ∈ u.powerset, if x ∈ t then g t x else 0 := sum_congr rfl byPoint
    _ = ∑ t ∈ u.powerset, ∑ x ∈ u, if x ∈ t then g t x else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro t ht
      rw [← sum_filter]
      congr 1
      exact Finset.ext fun x => by
        simp only [mem_filter]
        exact ⟨And.right, fun hx => ⟨mem_powerset.mp ht hx, hx⟩⟩

private theorem factorial_pred_mul (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) * ((n-1).factorial : ℝ) = n.factorial := by
  cases n with
  | zero => contradiction
  | succ n => simp [Nat.factorial_succ]

/-- The total change of any potential over the prefix sets of all orderings. -/
theorem factorial_flux (u : Finset ι) (f : Finset ι → ℝ) :
    (∑ t ∈ u.powerset, ∑ x ∈ u \ t,
      (t.card.factorial : ℝ) * (((u \ t).card - 1).factorial : ℝ) *
        (f (insert x t) - f t)) = u.card.factorial * (f u - f ∅) := by
  classical
  let a (t : Finset ι) : ℝ := t.card.factorial * (((u \ t).card - 1).factorial : ℝ)
  let b (t : Finset ι) : ℝ := ((t.card - 1).factorial : ℝ) * ((u \ t).card.factorial : ℝ)
  have coeff (t : Finset ι) (x : ι) (hx : x ∈ u \ t) : a t = b (insert x t) := by
    have he : u \ insert x t = (u \ t).erase x := by
      ext y
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    simp [a, b, he, card_insert_of_notMem (mem_sdiff.mp hx).2, card_erase_of_mem hx]
  have reindex : (∑ t ∈ u.powerset, ∑ x ∈ u \ t, a t * f (insert x t)) =
      ∑ t ∈ u.powerset, (t.card : ℝ) * (b t * f t) := by
    calc
      _ = ∑ t ∈ u.powerset, ∑ x ∈ u \ t, b (insert x t) * f (insert x t) := by
        apply sum_congr rfl
        intro t _
        exact sum_congr rfl fun x hx => by rw [coeff t x hx]
      _ = ∑ t ∈ u.powerset, ∑ _x ∈ t, b t * f t :=
        sum_insert_edges u (fun t _ => b t * f t)
      _ = _ := by simp
  have node (t : Finset ι) (ht : t ∈ u.powerset) :
      (t.card : ℝ) * (b t * f t) - ((u \ t).card : ℝ) * (a t * f t) =
        (if t = u then u.card.factorial * f u else 0) -
        (if t = ∅ then u.card.factorial * f ∅ else 0) := by
    have sub := mem_powerset.mp ht
    by_cases hzero : t = ∅
    · subst t
      by_cases hu : u = ∅
      · subst u
        simp [a,b]
      · have hcard := factorial_pred_mul u.card (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hu))
        simp [a,b,Ne.symm hu]
        linarith only [congrArg (fun z : ℝ => z * f ∅) hcard]
    by_cases hfull : t = u
    · subst t
      have hcard := factorial_pred_mul u.card (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hzero))
      simp [a,b,hzero]
      linarith only [congrArg (fun z : ℝ => z * f u) hcard]
    have hdiff : u \ t ≠ ∅ := by
      intro h
      exact hfull (Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp h))
    have h₁ := factorial_pred_mul t.card (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hzero))
    have h₂ := factorial_pred_mul (u \ t).card (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hdiff))
    simp only [a, b, if_neg hzero, if_neg hfull, sub_zero]
    linear_combination ((u \ t).card.factorial : ℝ) * f t * h₁ -
      (t.card.factorial : ℝ) * f t * h₂
  change (∑ t ∈ u.powerset, ∑ x ∈ u \ t, a t * (f (insert x t) - f t)) = _
  simp_rw [mul_sub, sum_sub_distrib]
  rw [reindex, ← sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  rw [sum_congr rfl node, sum_sub_distrib]
  simp

end OpenMathResearch.WeightedCycles

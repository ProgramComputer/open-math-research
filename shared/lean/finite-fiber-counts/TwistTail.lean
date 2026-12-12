import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace TwistTail

private theorem card_sextic_fiber {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) {a : F} (ha : a ≠ 0) (b : F) :
    (S.filter (fun u => a * u ^ 6 = b)).card ≤ 6 := by
  have hsubset : S.filter (fun u => a * u ^ 6 = b) ⊆ (Polynomial.nthRoots 6 (b / a)).toFinset := by
    intro u hu
    have he := (Finset.mem_filter.mp hu).2
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_nthRoots (by decide : 0 < 6)).mpr
    exact (eq_div_iff ha).mpr (by rwa [mul_comm])
  exact (Finset.card_le_card hsubset).trans
    (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots 6 (b / a)))

/-- The squared threshold times the number of exceptional nonzero multipliers
is bounded by six times the squared deviations summed over nonzero parameters. -/
theorem sextic_tail {p : ℕ} [Fact p.Prime] (W : ZMod p → ℤ) (H D : ℕ)
    {b₀ : ZMod p} (hb₀ : b₀ ≠ 0) :
    (D : ℤ)^2 *
        ↑(((Finset.univ.erase 0 : Finset (ZMod p)).filter
          (fun u => (D : ℤ)^2 ≤ (W (b₀ * u^6) - H)^2)).card) ≤
      6 * ∑ b ∈ (Finset.univ.erase 0 : Finset (ZMod p)), (W b - H)^2 := by
  let S : Finset (ZMod p) := Finset.univ.erase 0
  let f (u : ZMod p) := b₀ * u ^ 6
  let w (b : ZMod p) : ℤ := (W b - H)^2
  let B := S.filter (fun u => (D : ℤ)^2 ≤ w (f u))
  have hf (u) (hu : u ∈ S) : f u ∈ S := by
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
    exact mul_ne_zero hb₀ (pow_ne_zero _ hu)
  change (D : ℤ)^2 * (B.card : ℤ) ≤ 6 * ∑ b ∈ S, w b
  calc
    _ = ∑ u ∈ B, (D : ℤ)^2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ B, w (f u) := by
      exact Finset.sum_le_sum (fun _ hu => (Finset.mem_filter.mp hu).2)
    _ ≤ ∑ u ∈ S, w (f u) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ b ∈ S, ∑ u ∈ S.filter (fun u => f u = b), w (f u) :=
      (Finset.sum_fiberwise_of_maps_to hf _).symm
    _ ≤ ∑ b ∈ S, 6 * w b := by
      apply Finset.sum_le_sum
      intro b _
      rw [show (∑ u ∈ S.filter (fun u => f u = b), w (f u)) =
        ∑ u ∈ S.filter (fun u => f u = b), w b by
        exact Finset.sum_congr rfl (fun u hu => congrArg w (Finset.mem_filter.mp hu).2)]
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_sextic_fiber S hb₀ b) (sq_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

end TwistTail

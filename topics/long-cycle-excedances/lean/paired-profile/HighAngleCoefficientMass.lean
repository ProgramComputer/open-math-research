import WeightedMarkedBins
import CenteredMarkedProduct
import LiteralPrincipalTilt
import HighAngleScalarCaps

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open CycleProbability Finset Polynomial Real

/-- The empty product term is the only degree-zero contribution. -/
theorem occupied_product_constant {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 0 < k)
    (A : Finset ℤ) (C S : ℝ) (a : ℤ) :
    PowerSeries.coeff (R := ℂ) 0 (∏ q ∈ A.erase a, (1 + occupiedPrimitive k C S a q)) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff,map_prod]
  apply prod_eq_one
  intro q _
  rw [map_add,map_one,←PowerSeries.coeff_zero_eq_constantCoeff,occupied_primitive_below hd hk hk]
  simp

private theorem positive_degree_bin_le {k b t : ℕ} (hk : 0 < k) (ht : 4*t ≤ k*b) : degreeBin k t ≤ b := by
  unfold degreeBin
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hk).mpr
  have hkb : (b+1)*k = k*b+k := by ring
  rw [hkb]
  omega

/-- Truncated actual coefficient masses are bounded by a single evaluation
of their positive marked majorant at any base at least one. -/
theorem occupied_coefficient_tilt {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 0 < k)
    (A : Finset ℤ) (C S : ℝ) (a : ℤ) (N : ℕ) {base : ℝ} (hbase : 1 ≤ base) :
    let F := occupiedPrimitive k C S a
    (∑ t ∈ range (N+1), base^degreeBin k t * ‖PowerSeries.coeff (R := ℂ) t (∏ q ∈ A.erase a, (1+F q))‖) ≤
      (forgetDegree (markedAbsoluteProduct (A.erase a) k N F)).eval base := by
  let F := occupiedPrimitive k C S a
  let P := markedAbsoluteProduct (A.erase a) k N F
  change _ ≤ (forgetDegree P).eval base
  have ⟨hn,hs⟩ := marked_product_geometry (A.erase a) hk N
    (fun q t => ‖PowerSeries.coeff (R := ℂ) t (F q)‖) (fun _ _ _ => norm_nonneg _)
  change (∀ b t, 0 ≤ (P.coeff b).coeff t) at hn
  change (∀ b t, (P.coeff b).coeff t ≠ 0 → 4*t ≤ k*b ∧ k*b ≤ 5*t) at hs
  have hcomp : ∀ t ∈ range (N+1),
      base^degreeBin k t * ‖PowerSeries.coeff (R := ℂ) t (∏ q ∈ A.erase a, (1+F q))‖ ≤
      base^degreeBin k t * (P.eval 1).coeff t := by
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact marked_product_dominates (A.erase a) k N F
      (fun q _ r hr => occupied_primitive_below hd hk hr C S a q) (by have := mem_range.mp ht; omega)
  have hbudget := weighted_marked_cost P N (fun t => base^degreeBin k t) (fun b => base^b)
    hn (fun _ => by positivity) (fun b t _ h => pow_le_pow_right₀ hbase (positive_degree_bin_le hk (hs b t h).1))
  refine (sum_le_sum hcomp).trans (hbudget.trans_eq ?_)
  have hdeg : (forgetDegree P).natDegree ≤ P.natDegree := natDegree_map_le
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  apply sum_congr rfl
  intro b _
  ring

/-- Removing the constant term subtracts one from the mass estimate. -/
theorem occupied_positive_coefficient_mass {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 0 < k) (A : Finset ℤ) (C S : ℝ) (a : ℤ) (N : ℕ) {B : ℝ}
    (hB : (forgetDegree (markedAbsoluteProduct (A.erase a) k N (occupiedPrimitive k C S a))).eval 1 ≤ B) :
    (∑ t ∈ range N, ‖PowerSeries.coeff (R := ℂ) (t+1)
      (∏ q ∈ A.erase a, (1+occupiedPrimitive k C S a q))‖) ≤ B - 1 := by
  have hh := occupied_coefficient_tilt hd hk A C S a N (base:=1) le_rfl
  dsimp only at hh
  simp only [one_pow,one_mul] at hh
  rw [sum_range_succ',occupied_product_constant hd hk,norm_one] at hh
  linarith only [hh,hB]

/-- A sufficiently high occupied coefficient is small throughout the entire
finite pole window. -/
theorem occupied_high_coefficient {k t : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 0 < k) (ht : 18*k ≤ t) (A : Finset ℤ) (C S : ℝ) (a : ℤ)
    (hB : (forgetDegree (markedAbsoluteProduct (A.erase a) k t (occupiedPrimitive k C S a))).eval (9/8) ≤ 28) :
    ‖PowerSeries.coeff (R := ℂ) t (∏ q ∈ A.erase a, (1+occupiedPrimitive k C S a q))‖ ≤ 1/160 := by
  have hh := (occupied_coefficient_tilt hd hk A C S a t (base:=9/8) (by norm_num)).trans hB
  let F (u : ℕ) := (9/8:ℝ)^degreeBin k u * ‖PowerSeries.coeff (R := ℂ) u
    (∏ q ∈ A.erase a, (1+occupiedPrimitive k C S a q))‖
  have hp := single_le_sum (f:=F) (s:=range (t+1)) (fun u _ => by unfold F; positivity)
    (show t ∈ range (t+1) from mem_range.mpr (by omega))
  have hdeg : 72 ≤ degreeBin k t := by
    unfold degreeBin
    apply (Nat.le_div_iff_mul_le hk).mpr
    omega
  have hm : (9/8:ℝ)^72 * ‖PowerSeries.coeff (R := ℂ) t (∏ q ∈ A.erase a, (1+occupiedPrimitive k C S a q))‖ ≤ 28 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdeg) (norm_nonneg _)).trans (hp.trans hh)
  exact ((le_div_iff₀ (by positivity : 0 < (9/8:ℝ)^72)).mpr (by simpa only [mul_comm] using hm)).trans high_angle_atom_tail_cap

#print axioms occupied_product_constant
#print axioms occupied_coefficient_tilt
#print axioms occupied_positive_coefficient_mass
#print axioms occupied_high_coefficient
end OpenMathResearch.LongCycleExcedances

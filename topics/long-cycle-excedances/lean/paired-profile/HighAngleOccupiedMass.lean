import HighAnglePoleTwelve
import HighAnglePrimitiveMass
import LiteralPrincipalTilt
import PrincipalBinHeadTail
import PrimitiveLinearEnvelope
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section

namespace OpenMathResearch.LongCycleExcedances
open CycleProbability Finset Polynomial Real
open private odd_gap_denom_norm from PrimitiveLinearEnvelope

/-- The norm factor for one primitive, using the actual separation from the
selected distinguished pole. -/
def highAngleStarKernel (k : ℕ) (θ : ℝ) (a q : ℤ) : ℝ :=
  angularPoleRatio θ q ^ (k-1) / (|primitiveOddNumber q-primitiveOddNumber a| * ((k:ℝ)*sin θ))

theorem high_angle_primitive_norm {k s : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 0 < k) (hs : k ≤ s) {θ : ℝ} (hS : 0 < sin θ) {a q : ℤ} (hq : q ≠ a) :
    ‖PowerSeries.coeff (R := ℂ) s (occupiedPrimitive k (cos θ) (sin θ) a q)‖ ≤
      highAngleStarKernel k θ a q * ((k:ℝ)*|numeratorDiff k d s|) := by
  have hρ : angularPoleRatio θ q ≤ 1 := by
    have h := principal_pole_ratio_norm_le (cos θ) hS.ne' q
    rw [div_eq_mul_inv,norm_mul,principal_angular_unit,one_mul] at h
    exact h
  have hpow := pow_le_pow_of_le_one (show 0 ≤ angularPoleRatio θ q from norm_nonneg _) hρ
    (show k-1 ≤ s-1 by omega)
  have hb := coeff_cutoffCycleNumerator_eq_of_spec (s:=s) hd hk
  unfold cutoffCycleNumerator at hb
  rw [literalPrimitive_norm_formula hk hs _ hS.ne',hb,norm_mul,norm_div,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,odd_gap_denom_norm _ hS.le]
  change angularPoleRatio θ q ^ (s-1) / (|primitiveOddNumber q-primitiveOddNumber a| * sin θ) *
    |numeratorDiff k d s| ≤ _
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (by positivity)) (abs_nonneg _)).trans_eq
  unfold highAngleStarKernel
  have hgap : primitiveOddNumber q-primitiveOddNumber a ≠ 0 := by
    unfold primitiveOddNumber
    have h : (q:ℝ) ≠ (a:ℝ) := by exact_mod_cast hq
    exact fun he => h (by linarith)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  field_simp [hS.ne',hk0.ne',abs_ne_zero.mpr hgap]

private theorem eval_high_angle_primitive (k N : ℕ) (θ : ℝ) (a q : ℤ) (base : ℝ) :
    (forgetDegree (literalMarkedPrimitive k N (cos θ) (sin θ) a q)).eval base =
      ∑ s ∈ Icc k N, ‖PowerSeries.coeff (R := ℂ) s (occupiedPrimitive k (cos θ) (sin θ) a q)‖ *
        base^degreeBin k s := by
  rw [literalMarkedPrimitive,forgetDegree,markDegreeBin]
  simp only [Polynomial.map_sum,map_monomial,eval_finsetSum,eval_monomial]
  simp

/-- The same norm bound applies to the actual occupied product for every
finite choice of poles, including its tilted coefficient sum. -/
theorem high_angle_marked_product_bound {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 0 < k) {θ : ℝ} (hS : 0 < sin θ) (A : Finset ℤ) (a : ℤ) (N : ℕ)
    {base B E : ℝ} (hbase : 0 ≤ base)
    (hstar : ∑ q ∈ A.erase a, highAngleStarKernel k θ a q ≤ B)
    (hmass : ∑ s ∈ Icc k N, ((k:ℝ)*|numeratorDiff k d s|)*base^degreeBin k s ≤ E) :
    (forgetDegree (markedAbsoluteProduct (A.erase a) k N (occupiedPrimitive k (cos θ) (sin θ) a))).eval base ≤
      exp (B*E) := by
  rw [forget_marked_absolute_product]
  have hnn : 0 ≤ ∑ q ∈ A.erase a, highAngleStarKernel k θ a q := by
    exact sum_nonneg (fun q _ => by unfold highAngleStarKernel angularPoleRatio; positivity)
  apply product_tilt_cost_bound
  · intro q _
    rw [eval_high_angle_primitive]
    exact sum_nonneg (fun s _ => by positivity)
  have hterm (q : ℤ) (hq : q ∈ A.erase a) :
      (forgetDegree (literalMarkedPrimitive k N (cos θ) (sin θ) a q)).eval base ≤
        highAngleStarKernel k θ a q *
          (∑ s ∈ Icc k N, ((k:ℝ)*|numeratorDiff k d s|)*base^degreeBin k s) := by
    rw [eval_high_angle_primitive,mul_sum]
    apply sum_le_sum
    intro s hs
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (high_angle_primitive_norm hd hk (mem_Icc.mp hs).1 hS (ne_of_mem_erase hq)) (by positivity)
  apply (sum_le_sum hterm).trans
  rw [← sum_mul]
  exact mul_le_mul hstar hmass (by positivity) (hnn.trans hstar)

#print axioms high_angle_primitive_norm
#print axioms high_angle_marked_product_bound
end OpenMathResearch.LongCycleExcedances

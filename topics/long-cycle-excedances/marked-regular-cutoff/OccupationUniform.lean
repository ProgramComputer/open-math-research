import OccupationStar
import OccupationGeometry
import HighAngleCoefficientMass
import HighAngleStarMass

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset Polynomial CycleProbability
open private odd_gap_ge_two from SignedStarEnvelope

theorem occupation_exp_cap {z : ℝ} (hz : 0 ≤ z) (hmax : z < 16) :
    exp z ≤ ((1-z/16)^16)⁻¹ := by
  have h := exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ z/16) (by linarith only [hmax] : z/16 < 1)
  have hpow := pow_le_pow_left₀ (exp_pos _).le h 16
  have he := Real.exp_nat_mul (z/16) 16
  norm_num only [Nat.cast_ofNat] at he
  rw [show 16*(z/16)=z by ring] at he
  simpa only [he,one_div,inv_pow] using hpow

/-- This estimate is uniform in the distinguished pole, including all
distinguished poles outside the finite arithmetic head. -/
theorem occupation_uniform_star {e K : ℕ} (he : 3 ≤ e) (hK : 1 ≤ K) {u x : ℝ}
    (hu : 0 ≤ u) (hx : 0 < x) (guard : 1 ≤ u*(1-1/(K:ℝ))/(2*(e:ℝ)*x)*(33^2+1))
    (a : ℤ) (S : Finset ℤ) (ha : a ∉ S) :
    let W (q : ℤ) := occupationKernel e u x (1-1/(K:ℝ)) (primitiveOddNumber q)
    (∑ q ∈ S, W q/|primitiveOddNumber q-primitiveOddNumber a|) ≤
      ((∑ q ∈ signedHead 15, W q)+2*33^3*occupationKernel e u x (1-1/(K:ℝ)) 33)/2 := by
  let g := 1-1/(K:ℝ)
  let H := signedHead 15
  let W (q : ℤ) := occupationKernel e u x g (primitiveOddNumber q)
  let T := 2*33^3*occupationKernel e u x g 33
  have hKR : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hg : 0 ≤ g := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hKR)).mpr hKR)
  have hW (q : ℤ) : 0 ≤ W q := occupation_kernel_nonnegative hu hx hg q
  have h₁ := occupation_finite_star S H a W W hW (fun _ => le_rfl) (occupation_physical_tail he hu hx hg guard)
  rw [erase_eq_of_notMem ha] at h₁
  apply h₁.trans
  have hh : (∑ q ∈ H.erase a,W q/|primitiveOddNumber q-primitiveOddNumber a|) ≤ (∑ q ∈ H,W q)/2 := by
    rw [sum_div]
    apply (sum_le_sum (g:=fun q => W q/2) (fun q hq =>
      div_le_div_of_nonneg_left (hW q) (by norm_num) (odd_gap_ge_two (ne_of_mem_erase hq)))).trans
    exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) fun q _ _ => div_nonneg (hW q) (by norm_num)
  change _ + T/2 ≤ ((∑ q ∈ H,W q)+T)/2
  linarith only [hh]

/-- The omitted-pole product uses the same unweighted numerator estimate
as the high-angle argument, while the new radial bound controls its star. -/
theorem occupation_uniform_product {k : ℕ} (hk : 2 ≤ k) {θ A J : ℝ} (hS : 0 < sin θ)
    (hA : 0 < A) (has : A ≤ (k:ℝ)*sin θ) (hJ : 0 ≤ J) (hmax : (11/4)*J/A < 16)
    (S : Finset ℤ) (a : ℤ) (N : ℕ) (W : ℤ → ℝ)
    (hr : ∀ q ∈ S.erase a, angularPoleRatio θ q^(k-1) ≤ W q)
    (hstar : (∑ q ∈ S.erase a, W q/|primitiveOddNumber q-primitiveOddNumber a|) ≤ J) :
    (forgetDegree (markedAbsoluteProduct (S.erase a) k N (occupiedPrimitive k (cos θ) (sin θ) a))).eval 1 ≤
      ((1-((11/4)*J/A)/16)^16)⁻¹ := by
  have hw (q : ℤ) (hq : q ∈ S.erase a) : 0 ≤ W q := (pow_nonneg (norm_nonneg _) _).trans (hr q hq)
  have hs : (∑ q ∈ S.erase a, highAngleStarKernel k θ a q) ≤ J/A := by
    apply le_trans _ (div_le_div_of_nonneg_right hstar hA.le)
    rw [sum_div]
    apply sum_le_sum
    intro q hq
    change angularPoleRatio θ q^(k-1)/(_*((k:ℝ)*sin θ)) ≤ _
    rw [←div_div]
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hr q hq) (abs_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) hS.le)).trans
      (div_le_div_of_nonneg_left (div_nonneg (hw q hq) (abs_nonneg _)) hA has)
  have hm := (high_angle_numerator_mass (originalProbability_spec hk) hk N).le
  have hp := high_angle_marked_product_bound (originalProbability_spec hk) (by omega : 0 < k) hS S a N
    (base:=1) (by norm_num) hs (by simpa only [one_pow,mul_one] using hm)
  rw [show J/A*(11/4)=(11/4)*J/A by ring] at hp
  exact hp.trans (occupation_exp_cap (by positivity) hmax)

#print axioms occupation_exp_cap
#print axioms occupation_uniform_star
#print axioms occupation_uniform_product
end OpenMathResearch.LongCycleExcedances

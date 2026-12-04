import OccupationKernel
import PrimitiveNumeratorInputs
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability
open private odd_gap_denom_norm from PrimitiveLinearEnvelope

/-- The complete mass in a single bin at one actual occupied pole. The small
first bins use the existing telescoped numerator bounds, including degree 2k. -/
theorem original_occupation_bin {n k K N b e : ℕ} (he : 0 < e) (hK : 2 ≤ K)
    (heK : 2*e+1 ≤ K) (hKk : K ≤ k) (hb : 4 ≤ b)
    {u x a₀ θ : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hS : 0 < sin θ)
    (hload : u ≤ (n:ℝ)*sin θ^2) (hsize : (n:ℝ) ≤ x*(k:ℝ))
    (hA₀ : 0 < a₀) (hA : a₀ ≤ (k:ℝ)*sin θ) (q a : ℤ) :
    let g := checkerDegreeFloor b-1/(K:ℝ)
    let W := occupationKernel e u x g (primitiveOddNumber q)/|primitiveOddNumber q-primitiveOddNumber a|
    (forgetDegree (literalMarkedPrimitive k N (cos θ) (sin θ) a q)).coeff b ≤
      checkerDegreeMass K b*W/a₀ := by
  let T := primitiveDegrees k N b
  let g := checkerDegreeFloor b-1/(K:ℝ)
  let W := occupationKernel e u x g (primitiveOddNumber q)/|primitiveOddNumber q-primitiveOddNumber a|
  have hk : 2 ≤ k := le_trans hK hKk
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hKR : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hg₀ : 1 ≤ checkerDegreeFloor b := by
    by_cases h : b=4
    · simp [checkerDegreeFloor,h]
    · simp only [checkerDegreeFloor,if_neg h]
      have h4 : (4:ℝ) ≤ ((b-1:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ b-1 by omega)
      linarith only [h4]
  have hKinv : 1/(K:ℝ) ≤ 1 := (div_le_one hKR).mpr (by exact_mod_cast (show 1 ≤ K by omega))
  have hg : 0 ≤ g := sub_nonneg.mpr (hKinv.trans hg₀)
  have hv : 0 ≤ primitiveOddNumber q^2-1 := sub_nonneg.mpr (by
    simpa only [one_pow,sq_abs] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (primitive_odd_abs_ge_one q) 2)
  have hW : 0 ≤ W := by dsimp only [W,occupationKernel]; positivity
  obtain ⟨hnum,hatom,hfirst,hjump,hblock⟩ :=
    primitive_checker_numerator_inputs (originalProbability_spec hk) hk
  let d := originalProbability k
  have hmass := primitive_all_checker_bin_mass (N:=N) (i:=b) hK hKk
    (numeratorDiff k d) hatom hfirst hjump hblock
  have hpoint (s : ℕ) (hs : s ∈ T) :
      ‖PowerSeries.coeff s (occupiedPrimitive k (cos θ) (sin θ) a q)‖ ≤ |numeratorDiff k d s| * W/sin θ := by
    have hks := (mem_Icc.mp (mem_filter.mp hs).1).1
    have hdeg := (le_div_iff₀ hkR).mp (checker_degree_floor_le (by omega) hb hs)
    have hKK : 1 ≤ (1/(K:ℝ))*(k:ℝ) := by
      rw [one_div_mul_eq_div]
      exact (one_le_div hKR).mpr (by exact_mod_cast hKk)
    have hgm : g*(k:ℝ) ≤ ((s-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
      dsimp only [g]
      linarith only [hdeg,hKK]
    have hr := occupation_kernel_of_ratio he (by omega : 2*e ≤ s-1) hx hu hg hS hload hsize hgm q
    rw [literalPrimitive_norm_formula (by omega : 0 < k) hks _ hS.ne',hnum,norm_mul,norm_div,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,odd_gap_denom_norm _ hS.le]
    change ‖primitiveAngularPole q θ‖^(s-1)/(|primitiveOddNumber q-primitiveOddNumber a| * sin θ)*
      |numeratorDiff k d s| ≤ _
    apply (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hr (mul_nonneg (abs_nonneg _) hS.le)) (abs_nonneg _)).trans_eq
    dsimp only [W]
    ring
  have hm₀ : 0 ≤ (k:ℝ)*(∑ s ∈ T, |numeratorDiff k d s|) := by positivity
  change _ ≤ checkerDegreeMass K b*W/a₀
  calc
    _ = ∑ s ∈ T, ‖PowerSeries.coeff s (occupiedPrimitive k (cos θ) (sin θ) a q)‖ := by
      simp only [literalMarkedPrimitive,coeff_forgetDegree_markDegreeBin,T,primitiveDegrees,sum_filter]
    _ ≤ ∑ s ∈ T, |numeratorDiff k d s| * W/sin θ := sum_le_sum hpoint
    _ = ((k:ℝ)*(∑ s ∈ T, |numeratorDiff k d s|))*W/((k:ℝ)*sin θ) := by
      rw [←sum_div,←sum_mul]
      field_simp
    _ ≤ checkerDegreeMass K b*W/((k:ℝ)*sin θ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmass hW) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (hm₀.trans hmass) hW) hA₀ hA

#print axioms original_occupation_bin
end OpenMathResearch.LongCycleExcedances

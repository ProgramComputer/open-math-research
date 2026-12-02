import OccupationBin
import OccupationResidual
import AtomDegree

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real CycleProbability
open scoped PowerSeries
open private odd_gap_denom_norm from PrimitiveLinearEnvelope

/-- Exact numerator and radial factors of the single forced degree, before
summing over any other occupied pole. -/
theorem occupation_primitive_identity {k s : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 0 < k) (hs : k ≤ s) {θ : ℝ} (hS : 0 < sin θ) (a q : ℤ) :
    ‖PowerSeries.coeff s (occupiedPrimitive k (cos θ) (sin θ) a q)‖ =
      |numeratorDiff k d s| * ‖primitiveAngularPole q θ‖^(s-1)/
        (sin θ*|primitiveOddNumber q-primitiveOddNumber a|) := by
  have hb := coeff_cutoffCycleNumerator_eq_of_spec (s:=s) hd hk
  unfold cutoffCycleNumerator at hb
  rw [literalPrimitive_norm_formula hk hs _ hS.ne',hb,norm_mul,norm_div,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,odd_gap_denom_norm _ hS.le]
  change _ / _ * _ = _
  unfold primitiveAngularPole
  ring

/-- The outer cutoff jump contributes a second inverse angular load to a
regular marked factor. The radial and probability budgets use its forced degree. -/
theorem occupation_forced_mark {k s : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 0 < k)
    (hs : k ≤ s) {θ : ℝ} (hS : 0 < sin θ) (a q : ℤ) {v W A : ℝ}
    (hA : 0 < A) (hc : A ≤ (k:ℝ)*sin θ) (hv : (k:ℝ)^2*|numeratorDiff k d s| ≤ v)
    (hW : ‖primitiveAngularPole q θ‖^(s-1) ≤ W) :
    ‖PowerSeries.coeff s (occupiedPrimitive k (cos θ) (sin θ) a q)‖/sin θ ≤
      v*(W/|primitiveOddNumber q-primitiveOddNumber a|)/A^2 := by
  let gap := |primitiveOddNumber q-primitiveOddNumber a|
  let R := ‖primitiveAngularPole q θ‖^(s-1)
  let b := |numeratorDiff k d s|
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hgap : 0 ≤ gap := abs_nonneg _
  have hv₀ : 0 ≤ v := (mul_nonneg (sq_nonneg (k:ℝ)) (abs_nonneg _)).trans hv
  have hR : 0 ≤ R := pow_nonneg (norm_nonneg _) _
  have hcmp := mul_le_mul hv (div_le_div_of_nonneg_right hW hgap) (div_nonneg hR hgap) hv₀
  rw [occupation_primitive_identity hd hk hs hS]
  change b*R/(sin θ*gap)/sin θ ≤ v*(W/gap)/A^2
  calc
    _ = ((k:ℝ)^2*b)*(R/gap)/((k:ℝ)*sin θ)^2 := by
      rw [mul_pow,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
      field_simp <;> ring
    _ ≤ (v*(W/gap))/((k:ℝ)*sin θ)^2 := div_le_div_of_nonneg_right hcmp (sq_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hv₀ (div_nonneg (hR.trans hW) hgap))
      (sq_pos_of_pos hA) (pow_le_pow_left₀ hA.le hc 2)

/-- Choosing only cutoff-degree factors forces the exact number of selected
poles. Integer slab endpoints are not required. -/
theorem occupation_atom_count {k n h : ℕ} (hk : 0 < k) (hkn : k ≤ n+1)
    (he : n+1-k=h*k) {lo hi : ℚ} (hl : lo*(k:ℚ) ≤ n) (hu : (n:ℚ) ≤ hi*(k:ℚ)) :
    ⌊lo⌋₊ ≤ h ∧ h ≤ ⌊hi⌋₊ := by
  have hn : n+1=(h+1)*k := by rw [Nat.succ_mul]; omega
  have hn' : (n:ℚ)+1=((h:ℚ)+1)*(k:ℚ) := by exact_mod_cast hn
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hk₁ : (1:ℚ) ≤ k := by exact_mod_cast hk
  constructor
  · apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt' (Nat.succ_ne_zero h)).mpr
    apply (mul_lt_mul_iff_left₀ hk').mp
    push_cast
    linarith only [hl,hn']
  · apply Nat.le_floor
    apply (mul_le_mul_iff_left₀ hk').mp
    linarith only [hn',hu,hk₁]

#print axioms occupation_primitive_identity
#print axioms occupation_forced_mark
#print axioms occupation_atom_count
end OpenMathResearch.LongCycleExcedances

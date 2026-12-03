import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

/-- Contribution of one pole to the positive harmonic sum of degrees
two through the original cutoff minus one. -/
def principalHarmonic (k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (k-2), z^(j+2)/((j+2:ℕ):ℂ)

def radialHarmonicCost (k : ℕ) : ℚ :=
  let a : ℚ := 1+3/k
  let q : ℚ := 1-1/k
  q^k+((List.range (k-2)).map fun j => (a^(j+2)-q^(j+2))/((j+2:ℕ):ℚ)).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem radialHarmonicCost_checked :
    ∀ i : Fin 64, radialHarmonicCost (i.val+13) ≤ 9 := by decide +kernel

private theorem list_sum_range {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem lower_radialHarmonicCost {k : ℕ} (hk : 13 ≤ k) (hK : k ≤ 76) :
    radialHarmonicCost k ≤ 9 := by
  let i : Fin 64 := ⟨k-13, by omega⟩
  have h := radialHarmonicCost_checked i
  change radialHarmonicCost (k-13+13) ≤ 9 at h
  rwa [Nat.sub_add_cancel hk] at h

private theorem real_radialHarmonicCost {k : ℕ} {B : ℚ} (h : radialHarmonicCost k ≤ B) :
    (1-1/(k:ℝ))^k+(∑ j ∈ range (k-2),
      ((1+3/(k:ℝ))^(j+2)-(1-1/(k:ℝ))^(j+2))/((j+2:ℕ):ℝ)) ≤ (B:ℝ) := by
  have e := (Rat.cast_le (K:=ℝ)).mpr h
  unfold radialHarmonicCost at e
  rw [Rat.cast_add,Rat.cast_list_sum,List.map_map,list_sum_range] at e
  simpa only [Function.comp_apply,Rat.cast_one,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_pow,Rat.cast_add,Rat.cast_ofNat] using e

private theorem logTaylor_neg_eq (k : ℕ) (hk : 2 ≤ k) (z : ℂ) :
    Complex.logTaylor k (-z) = -z-principalHarmonic k z := by
  have ht (j : ℕ) : (-1:ℂ)^(j+1) * (-z)^j / (j:ℂ) = -(z^j/(j:ℂ)) := by
    rw [show -z = (-1:ℂ)*z by ring,mul_pow,pow_succ']
    calc
      _ = (-1:ℂ)*(((-1)^j)*((-1)^j))*z^j/(j:ℂ) := by ring
      _ = _ := by rw [←mul_pow]; norm_num [neg_div]
  rw [Complex.logTaylor]
  simp_rw [ht,sum_neg_distrib]
  have hk' : k = (k-2)+1+1 := by omega
  conv_lhs => rw [hk',sum_range_succ',sum_range_succ']
  simp [principalHarmonic,Nat.add_assoc,sub_eq_add_neg]

/-- The real linear term cancels in the quadratic upper bound for the
logarithm at an interior pole. -/
theorem log_one_sub_re_add_le (z : ℂ) (hz : 1-z ≠ 0) :
    (Complex.log (1-z)).re + z.re ≤ ‖z‖^2/2 := by
  have h := Real.log_le_sub_one_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))
  rw [Real.log_pow] at h
  have id : ‖(1:ℂ)-z‖^2 = 1-2*z.re+‖z‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.one_re,
      Complex.sub_im,Complex.one_im,zero_sub]
    ring
  rw [Complex.log_re]
  norm_num at h
  linarith only [h,id]

private theorem inner_harmonic_le {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ‖z‖ = 1-1/(k:ℝ)) : -(principalHarmonic k z).re ≤ 1/2+(1-1/(k:ℝ))^k := by
  have hk₀ : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hz₁ : ‖z‖ < 1 := by rw [hz]; linarith only [one_div_pos.mpr hk₀]
  have hb := Complex.norm_log_sub_logTaylor_le (k-1) (z := -z) (by simpa only [norm_neg] using hz₁)
  have hk' : k-1+1 = k := by omega
  rw [hk',norm_neg,←sub_eq_add_neg] at hb
  have hcast : (((k-1:ℕ):ℝ)+1) = (k:ℝ) := by exact_mod_cast hk'
  have hfactor : (1-‖z‖)⁻¹/(k:ℝ) = 1 := by rw [hz]; field_simp [hk₀.ne']; ring
  rw [hcast,mul_div_assoc,hfactor,mul_one,norm_sub_rev] at hb
  have herror := (Complex.re_le_norm _).trans hb
  rw [Complex.sub_re,logTaylor_neg_eq k hk z,Complex.sub_re,Complex.neg_re] at herror
  have hz' : 1-z ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [←he,norm_one] at hz₁
    linarith
  have hlog := log_one_sub_re_add_le z hz'
  have hnorm : ‖z‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz₁.le
  rw [hz] at herror
  linarith only [herror,hlog,hnorm]

/-- On the allowed inflated circle the real part of the actual, signed
one-pole logarithm stays uniformly small throughout the lower cutoffs. -/
theorem harmonic_circle_of_sharp_radial_cost {k : ℕ} (hk : 2 ≤ k) {B : ℚ}
    (hB : radialHarmonicCost k ≤ B)
    {A : ℝ} (hA : 1 ≤ A) (ha : A ≤ 1+3/(k:ℝ)) {u : ℂ} (hu : ‖u‖ = 1) :
    -(principalHarmonic k ((A:ℂ)*u)).re ≤ 1/2+(B:ℝ) := by
  let q : ℝ := 1-1/(k:ℝ)
  let a : ℝ := 1+3/(k:ℝ)
  let z : ℂ := (q:ℂ)*u
  let w : ℂ := (A:ℂ)*u
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using hk₁))
  have hqA : q ≤ A := by dsimp only [q]; linarith only [hA,show 0 ≤ 1/(k:ℝ) by positivity]
  have hz : ‖z‖ = q := by
    change ‖(q:ℂ)*u‖ = q
    rw [norm_mul,Complex.norm_of_nonneg hq,hu,mul_one]
  have hinner := inner_harmonic_le hk hz
  have hd :
      ‖principalHarmonic k w-principalHarmonic k z‖ ≤
        ∑ j ∈ range (k-2), (a^(j+2)-q^(j+2))/((j+2:ℕ):ℝ) := by
    rw [principalHarmonic,principalHarmonic,←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    have hpow := pow_le_pow_left₀ hq hqA (j+2)
    have hdif : w^(j+2)-z^(j+2) = ((A^(j+2)-q^(j+2):ℝ):ℂ)*u^(j+2) := by
      simp only [w,z,mul_pow,Complex.ofReal_sub,Complex.ofReal_pow,sub_mul]
    rw [←sub_div,norm_div,hdif,norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr hpow),
      norm_pow,hu,one_pow,mul_one,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (pow_le_pow_left₀ (by linarith) ha _) _)
      (Nat.cast_nonneg _)
  have hdiff := (Complex.re_le_norm (principalHarmonic k z-principalHarmonic k w)).trans
    ((norm_sub_rev _ _).le.trans hd)
  rw [Complex.sub_re] at hdiff
  have hsum := real_radialHarmonicCost hB
  change q^k+(∑ j ∈ range (k-2), (a^(j+2)-q^(j+2))/((j+2:ℕ):ℝ)) ≤ (B:ℝ) at hsum
  change -(principalHarmonic k w).re ≤ 1/2+(B:ℝ)
  change -(principalHarmonic k z).re ≤ 1/2+q^k at hinner
  linarith only [hsum,hdiff,hinner]

theorem harmonic_circle_of_radial_cost {k : ℕ} (hk : 2 ≤ k) {B : ℚ}
    (hB : radialHarmonicCost k ≤ B)
    {A : ℝ} (hA : 1 ≤ A) (ha : A ≤ 1+3/(k:ℝ)) {u : ℂ} (hu : ‖u‖ = 1) :
    -(principalHarmonic k ((A:ℂ)*u)).re ≤ 17/10+(B:ℝ) := by
  linarith only [harmonic_circle_of_sharp_radial_cost hk hB hA ha hu]

theorem lower_aspect13_radial_harmonic {k : ℕ} (hk : 13 ≤ k) (hK : k ≤ 76) :
    radialHarmonicCost k ≤ 9 := lower_radialHarmonicCost hk hK

theorem lower_aspect13_harmonic_circle {k : ℕ} (hk : 13 ≤ k) (hK : k ≤ 76)
    {A : ℝ} (hA : 1 ≤ A) (ha : A ≤ 1+3/(k:ℝ)) {u : ℂ} (hu : ‖u‖ = 1) :
    -(principalHarmonic k ((A:ℂ)*u)).re ≤ 107/10 := by
  convert harmonic_circle_of_radial_cost (by omega) (lower_aspect13_radial_harmonic hk hK)
    hA ha hu using 1
  norm_num

#print axioms harmonic_circle_of_radial_cost
#print axioms lower_aspect13_harmonic_circle
end OpenMathResearch.LongCycleExcedances

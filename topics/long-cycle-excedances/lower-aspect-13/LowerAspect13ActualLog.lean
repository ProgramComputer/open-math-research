import LowerAspect13PoleDecomposition
import ConjugateHarmonic
import NumeratorTaylorContraction

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

open private pole_norm_on_half pole_norm_zero from NumeratorOddPoleMoment

def lowerHarmonicPrefix (k : ℕ) : ℝ :=
  ∑ j ∈ range (k-2), 1/((j+2:ℕ):ℝ)

def harmonicLogCost (B : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  2*(1/2+B)+lowerHarmonicPrefix k+min (lowerHarmonicPrefix k) (numeratorRadius s/(2*π))+(1+3/(k:ℝ))*‖numeratorLogSeries s 1‖+
    ∑ j ∈ range (k-2), ‖nonprincipalLogSeries s (j+2)‖*((1+3/(k:ℝ))^(j+2)+1)

abbrev lowerHarmonicLogCost := harmonicLogCost 9

private def remainingNumeratorTaylor (k : ℕ) (s : ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (k-2), nonprincipalLogSeries s (j+2)*z^(j+2)

private def principalRatio (s : ℝ) (i : ℤ) : ℂ := (numeratorRadius s:ℂ)/numeratorPole s i

private theorem numerator_taylor_split_principal {k : ℕ} (hk : 2 ≤ k) (s : ℝ) (z : ℂ) :
    numeratorTaylor k (numeratorLogSeries s) z =
      numeratorLogSeries s 1*z + remainingNumeratorTaylor k s z -
        principalHarmonic k (principalRatio s 0*z) -
        principalHarmonic k (principalRatio s (-1)*z) := by
  have hk' : 2+(k-2) = k := by omega
  have hsplit (j : ℕ) : numeratorLogSeries s (2+j)*z^(2+j) =
      nonprincipalLogSeries s (2+j)*z^(2+j) -
        (principalRatio s 0*z)^(2+j)/((2+j:ℕ):ℂ) -
        (principalRatio s (-1)*z)^(2+j)/((2+j:ℕ):ℂ) := by
    rw [numerator_log_split_principal s (by omega : 2 ≤ 2+j)]
    simp only [principalRatio,mul_pow]
    ring
  conv_lhs => rw [numeratorTaylor,←hk',sum_range_add]
  simp_rw [hsplit,sum_sub_distrib]
  simp only [show (2:ℕ)=1+1 by decide,sum_range_succ,range_one,sum_singleton,
    numeratorLogSeries,if_true,pow_zero,zero_mul,zero_add,pow_one]
  simp only [remainingNumeratorTaylor,principalHarmonic,Nat.add_comm 2]
  norm_num
  ring

private theorem principalRatio_norm (s : ℝ) {i : ℤ} (hi : i=0 ∨ i= -1) :
    ‖principalRatio s i‖ = 1 := by
  have he : ‖numeratorPole s i‖ = numeratorRadius s := by
    rcases hi with h | h
    · rw [h,pole_norm_zero]
    · rw [h]
      simpa only [Int.natCast_zero,neg_zero,zero_sub] using
        (pole_norm_on_half s 0).trans (pole_norm_zero s)
  rw [principalRatio,norm_div,he,Complex.norm_of_nonneg (numeratorRadius_pos s).le,
    div_self (numeratorRadius_pos s).ne']

private theorem principal_harmonic_abs {k : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    (principalHarmonic k z).re ≤ lowerHarmonicPrefix k := by
  apply (Complex.re_le_norm _).trans
  unfold principalHarmonic lowerHarmonicPrefix
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_div,norm_pow,hz,one_pow,Complex.norm_natCast]

/-- At the conjugate principal pole the phase is the ratio of the two
poles. Its distance from one is exactly twice pi divided by their radius. -/
private theorem conjugate_principal_harmonic {k : ℕ} (s : ℝ) :
    let p := numeratorPole s 0/(numeratorRadius s:ℂ)
    (principalHarmonic k (principalRatio s (-1)*p)).re ≤ numeratorRadius s/(2*π) := by
  intro p
  let u := numeratorPole s 0 / numeratorPole s (-1)
  have hr := numeratorRadius_pos s
  have hn : ‖numeratorPole s (-1)‖ = numeratorRadius s := by
    simpa only [Int.natCast_zero,neg_zero,zero_sub] using
      (pole_norm_on_half s 0).trans (pole_norm_zero s)
  have hn₀ : numeratorPole s (-1) ≠ 0 := norm_pos_iff.mp (hn.trans_gt hr)
  have hid : principalRatio s (-1)*p = u := by
    dsimp only [principalRatio,p,u]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne',hn₀]
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div,pole_norm_zero,hn,div_self hr.ne']
  have hd : numeratorPole s (-1)-numeratorPole s 0 = ((-(2*π):ℝ):ℂ)*Complex.I := by
    simp only [numeratorPole,Int.cast_neg,Int.cast_one,Int.cast_zero,Complex.ofReal_neg,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hsep : ‖1-u‖ = 2*π/numeratorRadius s := by
    have e : 1-u = (numeratorPole s (-1)-numeratorPole s 0)/numeratorPole s (-1) := by
      dsimp only [u]
      field_simp [hn₀]
    rw [e,norm_div,hd,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_neg,abs_of_nonneg (by positivity),hn]
  have h := principalHarmonic_gap (k:=k) u hu
  rw [hsep] at h
  rw [hid]
  apply (Complex.re_le_norm _).trans
  apply (le_div_iff₀ (mul_pos (by norm_num) pi_pos)).mpr
  rw [div_mul_eq_mul_div,(div_le_iff₀ hr)] at h
  linarith only [h]

private theorem principal_harmonic_circle_point {k : ℕ} (hk : 2 ≤ k) {B : ℚ}
    (hB : radialHarmonicCost k ≤ B)
    {z : ℂ} (hz : 1 ≤ ‖z‖) (hA : ‖z‖ ≤ 1+3/(k:ℝ)) :
    -(principalHarmonic k z).re ≤ 1/2+(B:ℝ) := by
  let u := z/(‖z‖:ℂ)
  have hs : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
  have hu : ‖u‖ = 1 := by
    rw [show ‖u‖=‖z/(‖z‖:ℂ)‖ from rfl,norm_div,Complex.norm_of_nonneg hs.le,div_self hs.ne']
  have hu' : (‖z‖:ℂ)*u = z := by
    dsimp only [u]
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
  rw [←hu']
  exact harmonic_circle_of_sharp_radial_cost hk hB hz hA hu

private theorem remaining_real_difference {k : ℕ} {s A : ℝ} {z p : ℂ}
    (hz : ‖z‖ ≤ A) (hp : ‖p‖ = 1) :
    (remainingNumeratorTaylor k s z-remainingNumeratorTaylor k s p).re ≤
      ∑ j ∈ range (k-2), ‖nonprincipalLogSeries s (j+2)‖*(A^(j+2)+1) := by
  apply (Complex.re_le_norm _).trans
  unfold remainingNumeratorTaylor
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [←mul_sub,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_pow,hp,one_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz _) le_rfl

/-- Actual numerator growth on any admissible circle, using only the real
logarithm difference that enters its modulus. -/
theorem actual_log_bound_of_radial_cost {k : ℕ} (hk : 2 ≤ k) {B : ℚ}
    (hB : radialHarmonicCost k ≤ B)
    {s : ℝ} (hs : 0 ≤ s) {w : ℂ}
    (hlo : numeratorRadius s ≤ ‖w‖)
    (hhi : ‖w‖ ≤ (1+3/(k:ℝ))*numeratorRadius s) :
    let r := numeratorRadius s
    let G := fun v : ℂ => numeratorTaylor k (numeratorLogSeries s) (v/(r:ℂ))
    (G w-G (numeratorPole s 0)).re ≤ harmonicLogCost (B:ℝ) k s := by
  intro r G
  let z := w/(r:ℂ)
  let p := numeratorPole s 0/(r:ℂ)
  let A := 1+3/(k:ℝ)
  have hr : 0 < r := numeratorRadius_pos s
  have hzlo : 1 ≤ ‖z‖ := by
    rw [show ‖z‖=‖w/(r:ℂ)‖ from rfl,norm_div,Complex.norm_of_nonneg hr.le]
    exact (one_le_div hr).mpr hlo
  have hzhi : ‖z‖ ≤ A := by
    rw [show ‖z‖=‖w/(r:ℂ)‖ from rfl,norm_div,Complex.norm_of_nonneg hr.le]
    exact (div_le_iff₀ hr).mpr hhi
  have hp : ‖p‖ = 1 := by
    rw [show ‖p‖=‖numeratorPole s 0/(r:ℂ)‖ from rfl,norm_div,Complex.norm_of_nonneg hr.le]
    change ‖numeratorPole s 0‖/numeratorRadius s = 1
    rw [pole_norm_zero,div_self hr.ne']
  have hpos (i : ℤ) (hi : i=0 ∨ i= -1) :
      (principalHarmonic k (principalRatio s i*p)).re ≤ lowerHarmonicPrefix k := by
    apply principal_harmonic_abs
    rw [norm_mul,principalRatio_norm s hi,hp,mul_one]
  have hcomp := le_min (hpos (-1) (Or.inr rfl)) (conjugate_principal_harmonic (k:=k) s)
  have hneg (i : ℤ) (hi : i=0 ∨ i= -1) :
      -(principalHarmonic k (principalRatio s i*z)).re ≤ 1/2+(B:ℝ) := by
    apply principal_harmonic_circle_point hk hB
    · rwa [norm_mul,principalRatio_norm s hi,one_mul]
    · rwa [norm_mul,principalRatio_norm s hi,one_mul]
  have hlin₀ : 0 ≤ (numeratorLogSeries s 1*p).re := by
    unfold numeratorLogSeries
    simp only [one_ne_zero,if_false,if_true,Complex.mul_re,Complex.ofReal_im,Complex.div_ofReal_re,
      p,numeratorPole,Complex.add_re,Complex.ofReal_re]
    norm_num
    positivity
  have hlin : (numeratorLogSeries s 1*z).re ≤ A*‖numeratorLogSeries s 1‖ := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,mul_comm A]
    exact mul_le_mul_of_nonneg_left hzhi (norm_nonneg _)
  have hrest := remaining_real_difference (k:=k) (s:=s) hzhi hp
  change (numeratorTaylor k (numeratorLogSeries s) z-
    numeratorTaylor k (numeratorLogSeries s) p).re ≤ _
  rw [numerator_taylor_split_principal hk s z,numerator_taylor_split_principal hk s p]
  simp only [harmonicLogCost,Complex.sub_re,Complex.add_re] at hrest ⊢
  change _ ≤ 2*(1/2+(B:ℝ))+lowerHarmonicPrefix k+min (lowerHarmonicPrefix k) (numeratorRadius s/(2*π))+A*‖numeratorLogSeries s 1‖+_
  linarith only [hrest,hlin,hlin₀,hpos 0 (Or.inl rfl),hcomp,
    hneg 0 (Or.inl rfl),hneg (-1) (Or.inr rfl)]

theorem lower_aspect13_actual_log_bound {k : ℕ} (hk : 13 ≤ k) (hK : k ≤ 76)
    {s : ℝ} (hs : 0 ≤ s) {w : ℂ}
    (hlo : numeratorRadius s ≤ ‖w‖)
    (hhi : ‖w‖ ≤ (1+3/(k:ℝ))*numeratorRadius s) :
    let r := numeratorRadius s
    let G := fun v : ℂ => numeratorTaylor k (numeratorLogSeries s) (v/(r:ℂ))
    (G w-G (numeratorPole s 0)).re ≤ lowerHarmonicLogCost k s := by
  simpa only [Rat.cast_ofNat] using
    actual_log_bound_of_radial_cost (by omega) (lower_aspect13_radial_harmonic hk hK) hs hlo hhi

#print axioms actual_log_bound_of_radial_cost
#print axioms lower_aspect13_actual_log_bound
end OpenMathResearch.LongCycleExcedances

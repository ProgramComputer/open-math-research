import GaussianPolicy
import GaussianMoments

/-! Compare the two integrals on the square before using equality on its complement. -/
noncomputable section
open MeasureTheory Set
namespace Sensor

abbrev old := weightedLoss maxSchedule meanEstimate
abbrev trial := weightedLoss send readPacket

private lemma sqBound {x : ℝ} (hx : x ∈ segment) : x^2 ≤ 1/16 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) ((memSegment x).mp hx) 2
  rw [sq_abs] at h
  norm_num at h
  exact h

private lemma lowerPoint (z : ℝ × ℝ) (hz : z ∈ box) :
    15 * (z.1^2 * z.2^2) ≤ old z := by
  have hx := sqBound hz.1
  have hy := sqBound hz.2
  have h : 16 * (z.1^2 * z.2^2) ≤ min (z.1^2) (z.2^2) := by
    apply le_min
    · nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg z.1)]
    · nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg z.2)]
  have hw : 15/16 ≤ weight z.1 * weight z.2 := by
    rw [weight, weight, ← Real.exp_add]
    apply le_trans _ (Real.add_one_le_exp _)
    linarith
  rw [old, weightedLoss, maxLoss]
  calc
    _ = 16 * (z.1^2 * z.2^2) * (15/16) := by ring
    _ ≤ _ := mul_le_mul h hw (by norm_num) (le_min (sq_nonneg _) (sq_nonneg _))

private lemma upperPoint (z : ℝ × ℝ) (hz : z ∈ box) :
    trial z + trial z.swap ≤ err z.1 + err z.2 := by
  rcases z with ⟨x, y⟩
  have h : loss send readPacket (x,y) + loss send readPacket (y,x) = err x + err y := by
    rw [inside x y hz.1 hz.2, inside y x hz.2 hz.1]
    by_cases he : side x = side y
    · rw [ite_eq_left he, ite_eq_left he.symm, add_comm]
    · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]
  have hw : weight x * weight y ≤ 1 := by
    rw [weight, weight, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [sq_nonneg x, sq_nonneg y]
  change loss send readPacket (x,y) * (weight x * weight y) +
    loss send readPacket (y,x) * (weight y * weight x) ≤ err x + err y
  rw [mul_comm (weight y), ← add_mul, h]
  exact mul_le_of_le_one_right (add_nonneg (sq_nonneg _) (sq_nonneg _)) hw

private lemma boxCompact : IsCompact box := isCompact_Icc.prod isCompact_Icc

lemma lower (ho : Integrable old volume) :
    15 * ((1/96 : ℝ) * (1/96)) ≤ ∫ z in box, old z := by
  have hc : Continuous (fun z : ℝ × ℝ => 15 * (z.1^2 * z.2^2)) := by fun_prop
  have hi : IntegrableOn (fun z : ℝ × ℝ => 15 * (z.1^2 * z.2^2)) box volume :=
    hc.continuousOn.integrableOn_compact boxCompact
  have h := setIntegral_mono_on hi ho.integrableOn boxMeas lowerPoint
  rw [integral_const_mul, box, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => x^2) (fun y : ℝ => y^2), segment, second] at h
  exact h

lemma upper (hn : Integrable trial volume) :
    (∫ z in box, trial z) + (∫ z in box, trial z) ≤ 1/384 := by
  have hs : Integrable (fun z : ℝ × ℝ => trial z.swap) volume := hn.swap
  have hx : IntegrableOn (fun z : ℝ × ℝ => err z.1) box volume :=
    (show Continuous (fun z : ℝ × ℝ => err z.1) by unfold err; fun_prop).continuousOn.integrableOn_compact boxCompact
  have hy : IntegrableOn (fun z : ℝ × ℝ => err z.2) box volume :=
    (show Continuous (fun z : ℝ × ℝ => err z.2) by unfold err; fun_prop).continuousOn.integrableOn_compact boxCompact
  have hw : (∫ z in box, trial z.swap) = ∫ z in box, trial z := by
    rw [box, Measure.volume_eq_prod, setIntegral_prod_swap segment segment trial]
  have he : (∫ z : ℝ × ℝ in box, err z.1) = 1/384 * (1/2) := by
    have h := setIntegral_prod_mul (μ := volume) (ν := volume) err (fun _ : ℝ => (1 : ℝ)) segment segment
    simp only [mul_one, err, segment, centered, length] at h
    exact h
  have hf : (∫ z : ℝ × ℝ in box, err z.2) = 1/384 * (1/2) := by
    have h := setIntegral_prod_mul (μ := volume) (ν := volume) (fun _ : ℝ => (1 : ℝ)) err segment segment
    simp only [one_mul, err, segment, centered, length] at h
    rw [mul_comm]
    exact h
  have h : (∫ z in box, trial z + trial z.swap) ≤ ∫ z in box, err z.1 + err z.2 :=
    setIntegral_mono_on (hn.integrableOn.add hs.integrableOn) (hx.add hy) boxMeas upperPoint
  rw [integral_add hn.integrableOn hs.integrableOn, hw, integral_add hx hy, he, hf] at h
  linarith

theorem improvement (hn : Integrable trial volume) (ho : Integrable old volume) :
    risk send readPacket < risk maxSchedule meanEstimate := by
  have eq : (∫ z in boxᶜ, trial z) = ∫ z in boxᶜ, old z := by
    apply setIntegral_congr_fun boxMeas.compl
    intro z hz
    rw [trial, old, weightedLoss, weightedLoss, outside z hz]
  unfold risk
  apply mul_lt_mul_of_pos_left _ (by positivity)
  change (∫ z, trial z) < ∫ z, old z
  rw [← integral_add_compl boxMeas hn, ← integral_add_compl boxMeas ho, eq]
  linarith [lower ho, upper hn]

end Sensor

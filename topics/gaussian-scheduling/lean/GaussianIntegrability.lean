import GaussianPolicy

/-! A common integrable bound for both policies under the standard Gaussian density. -/

open MeasureTheory

namespace Sensor

private lemma weightedLossMeasurable {u : Scheduler} {e : Estimator}
    (hu : Measurable u) (he : Measurable e) : Measurable (weightedLoss u e) := by
  have hval : Measurable (fun z : ℝ × ℝ => if u z then z.1 else z.2) :=
    Measurable.ite (p := fun z => u z = true) (hu (measurableSet_singleton true))
      measurable_fst measurable_snd
  have hp : Measurable (packet u) := hu.prodMk hval
  have hest : Measurable (fun z => e (packet u z)) := he.comp hp
  have hl : Measurable (loss u e) :=
    ((measurable_fst.sub hest.fst).pow_const (2 : ℕ)).add
      ((measurable_snd.sub hest.snd).pow_const (2 : ℕ))
  have hw : Measurable weight :=
    ((measurable_id'.pow_const (2 : ℕ)).const_mul (-(1 / 2 : ℝ))).exp
  exact hl.mul ((hw.comp measurable_fst).mul (hw.comp measurable_snd))

/-- The bound separates into two integrable functions of a single coordinate. -/
private lemma integrableOfBound {u : Scheduler} {e : Estimator}
    (hu : Measurable u) (he : Measurable e) (h : ∀ z, loss u e z ≤ z.1 ^ 2 + 1) :
    Integrable (weightedLoss u e) volume := by
  have hb : 0 < (1 / 2 : ℝ) := by norm_num
  have hw : Integrable weight volume := integrable_exp_neg_mul_sq hb
  have hs : Integrable (fun x : ℝ => x ^ 2 * weight x) volume := by
    simpa only [weight, Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  have hd : Integrable (fun z : ℝ × ℝ =>
      (z.1 ^ 2 * weight z.1 + weight z.1) * weight z.2) volume :=
    (hs.add hw).mul_prod hw
  refine hd.mono' (weightedLossMeasurable hu he).aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  have hwz : 0 ≤ weight z.1 * weight z.2 :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hlz : 0 ≤ loss u e z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [weightedLoss, Real.norm_of_nonneg (mul_nonneg hlz hwz)]
  calc
    _ ≤ (z.1 ^ 2 + 1) * (weight z.1 * weight z.2) :=
      mul_le_mul_of_nonneg_right (h z) hwz
    _ = (z.1 ^ 2 * weight z.1 + weight z.1) * weight z.2 := by ring

private lemma oldBound (z : ℝ × ℝ) : loss maxSchedule meanEstimate z ≤ z.1 ^ 2 + 1 := by
  rw [maxLoss]
  exact (min_le_left _ _).trans (le_add_of_nonneg_right zero_le_one)

lemma oldInt : Integrable (weightedLoss maxSchedule meanEstimate) volume :=
  integrableOfBound maxMeas meanMeas oldBound

private lemma errBound (x : ℝ) (hx : x ∈ segment) : err x ≤ 1 := by
  have h : |(|x| - 1 / 8)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [abs_nonneg x], by linarith [(memSegment x).mp hx]⟩
  simpa only [err, sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma newInt : Integrable (weightedLoss send readPacket) volume := by
  refine integrableOfBound sendMeas readMeas ?_
  rintro ⟨x, y⟩
  by_cases h : (x, y) ∈ box
  · rw [inside x y h.1 h.2]
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg x))
    split
    · exact errBound y h.2
    · exact errBound x h.1
  · rw [outside _ h]
    exact oldBound (x, y)

end Sensor

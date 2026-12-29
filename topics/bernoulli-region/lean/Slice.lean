import Bend

noncomputable section
namespace Tilt
open Real Set

def base (r a : ℝ) := absc a (along r a)
def ordinate (r a : ℝ) := J a * sqrt (1 - r) / along r a
def speed (r a : ℝ) := J a * (C a * L a) * (bend r a - r) /
    (along r a * (along r a * L (along r a)))

variable {r a : ℝ}

theorem Rate.ord_eq (hr : Rate r) (ha : 0 ≤ a) :
    high a (along r a) = ordinate r a := by
  rw [high, hr.rel ha, mul_div_cancel_right₀ _ (Q_pos0 ha).ne']
  rfl

theorem Rate.speed_pos (hr : Rate r) (ha : 0 < a) : 0 < speed r a := by
  have hs := hr.along_pos ha.le
  exact div_pos (mul_pos (mul_pos (J_pos ha) (mul_pos (C_pos ha) (L_pos ha)))
    (sub_pos.mpr (hr.lt.trans (hr.bend_gt ha)))) (mul_pos hs (mul_pos hs (L_pos hs)))

theorem Rate.base_cont (hr : Rate r) : ContinuousOn (base r) (Ici 0) := by
  intro u hu
  exact (((X_cont.continuousAt.comp (hr.cont hu)).sub J_cont.continuousAt).div
    (hr.cont hu) (hr.along_pos hu).ne').continuousWithinAt

theorem Rate.ord_cont (hr : Rate r) : ContinuousOn (ordinate r) (Ici 0) := by
  intro u hu
  exact ((J_cont.continuousAt.mul continuousAt_const).div
    (hr.cont hu) (hr.along_pos hu).ne').continuousWithinAt

theorem bend_id (r : ℝ) (ha : 0 < a) :
    C a * L a * bend r a = H a * (along r a * L (along r a)) + L a := by
  have hc := C_pos ha
  have hl := L_pos ha
  rw [bend, gap, H, X, X]
  have he : C a = 1 + a * L a + a := rfl
  have hf : C a * L a * ((1 + 1 / L a) / C a) = 1 + L a := by
    field_simp
    ring
  rw [mul_add, ← mul_assoc, hf, he]
  ring

theorem Rate.base_deriv (hr : Rate r) (ha : 0 < a) :
    HasDerivAt (base r) (speed r a) a := by
  have hs := hr.along_pos ha.le
  have h := hr.along_deriv ha
  refine ((((derivX hs).comp a h).sub (derivJ ha)).div h hs.ne').congr_deriv ?_
  have hl := L_pos hs
  have hq : Q (along r a) = r * (J a * C a) := by rw [J_mul_C, hr.rel ha.le]
  change (((X (along r a) - Q (along r a)) / along r a * (L a / L (along r a)) -
    -(H a) * J a) * along r a - (X (along r a) - J a) * (L a / L (along r a))) /
    along r a ^ 2 = speed r a
  rw [speed, hq, mul_assoc (J a) (C a * L a), mul_sub (C a * L a), bend_id _ ha]
  field_simp
  ring

theorem Rate.ord_deriv (hr : Rate r) (ha : 0 < a) :
    HasDerivAt (ordinate r) (-(weight r a) * speed r a) a := by
  have hs := hr.along_pos ha.le
  have h := hr.along_deriv ha
  refine (((derivJ ha).mul_const (sqrt (1-r))).div h hs.ne').congr_deriv ?_
  have hl := L_pos hs
  have hk := sub_pos.mpr (hr.lt.trans (hr.bend_gt ha))
  have he : -(weight r a) * speed r a =
      -sqrt (1-r) * J a * (C a * L a * bend r a) /
      (along r a * (along r a * L (along r a))) := by
    rw [weight, speed]
    field_simp
  rw [he, bend_id _ ha]
  field_simp
  ring

theorem Rate.base_mono (hr : Rate r) : StrictMonoOn (base r) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) hr.base_cont
  intro u hu
  rw [interior_Ici, mem_Ioi] at hu
  rw [(hr.base_deriv hu).deriv]
  exact hr.speed_pos hu

end Tilt
end

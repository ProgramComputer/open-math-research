import PowerSlope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The mixing coefficient for the concave-power exchange increases with elapsed time. -/

noncomputable section
namespace PowerOrder

/-- The reciprocal of a normalized slope for a concave power is a secant
slope for the convex inverse function. -/
private lemma reciprocal_slope_mono {p u v : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    1 / S p u ≤ 1 / S p v := by
  have hv0 := hu.trans huv
  have hvp := Real.rpow_lt_rpow hv0 hv hp
  rw [Real.one_rpow] at hvp
  have h := Real.rpow_le_rpow hu huv hp.le
  have hconv := convexOn_rpow ((one_le_div hp).mpr hp1.le)
  have hm := hconv.secant_mono (a := 1) (x := u^p) (y := v^p)
    (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (Real.rpow_nonneg hu _))
    (Set.mem_Ici.mpr (Real.rpow_nonneg hv0 _)) (h.trans_lt hvp).ne hvp.ne h
  simp only [← Real.rpow_mul hu, ← Real.rpow_mul hv0, mul_one_div_cancel hp.ne',
    Real.rpow_one, Real.one_rpow] at hm
  unfold S
  rw [one_div, one_div, inv_div, inv_div, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [← neg_div_neg_eq (1-v) (1-v^p), neg_sub, neg_sub]
  exact hm

private lemma coeff_eq {p a b t : ℝ} (hp : 0 < p) (ht : 0 < t) (ha : 0 < a) :
    coeff p a b t = 1 - delta p t b / delta p t a := by
  have h := delta_pos hp ht.le ha
  unfold coeff
  rw [← div_self h.ne', ← sub_div]
  unfold delta
  ring

theorem coeff_mono {p a b x y : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 0 < b)
    (hab : b < a) (hx : 0 < x) (hxy : x ≤ y) :
    coeff p a b x ≤ coeff p a b y := by
  have ha := hb.trans hab
  let f (s : ℝ) := 1 - delta p s b / delta p s a
  have hd : ∀ t : ℝ, 0 < t → ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d := by
    intro t ht
    have da := delta_pos hp ht.le ha
    have db := delta_pos hp ht.le hb
    have h := reciprocal_slope_mono hp hp1 (div_nonneg ht.le (add_pos ht ha).le)
      (div_le_div_of_nonneg_left ht.le (add_pos ht hb) (add_le_add_right hab.le t))
      ((div_lt_one (add_pos ht hb)).mpr (lt_add_of_pos_right t hb))
    refine ⟨_, ((delta_deriv hp ht hb).div (delta_deriv hp ht ha) da.ne').const_sub 1, ?_⟩
    apply neg_nonneg.mpr
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply sub_nonpos.mpr
    calc
      _ ≤ p / t * (1 - 1 / S p (t / (t+a))) * delta p t b * delta p t a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (div_pos hp ht).le) db.le) da.le
      _ = _ := by ring
  have hf : DifferentiableOn ℝ f (Set.Ioi 0) := by
    intro t ht
    obtain ⟨_, hd', _⟩ := hd t ht
    exact hd'.differentiableAt.differentiableWithinAt
  rw [coeff_eq hp hx ha, coeff_eq hp (hx.trans_le hxy) ha]
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0) hf.continuousOn
    (hf.mono interior_subset) _ hx (hx.trans_le hxy) hxy
  intro t ht
  obtain ⟨_, hd', h⟩ := hd t (interior_subset ht)
  exact hd'.deriv.symm ▸ h

end PowerOrder

import BasicTilt
import SignAlgebra

/-! Passage from the positive-tilt derivative condition to the height tests.
The argument only uses positive arguments of `J`. To justify this restriction,
we exclude a change of derivative sign by an intermediate value argument. -/
noncomputable section
namespace Tilt
open Real
namespace SignAux

variable {p q a s : ℝ}

theorem K_eq (hs : 0 < s) : K p q s = J a ↔ 1 - p - q = absc a s := by
  rw [absc, eq_div_iff hs.ne', K]
  constructor <;> intro h <;> linarith only [h]

/-- The threshold is exactly the tilt for which the derivative would vanish. -/
theorem height_iff (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (ha : 0 < a) (has : a < s) (he : 1 - p - q = absc a s) :
    |p - q| < high a s ↔ B p q s < a := by
  have hs := ha.trans has
  have hsq : 0 ≤ 1 - Q s / Q a :=
    sub_nonneg.mpr ((div_lt_one (Q_pos ha)).mpr (Q_anti ha.le hs.le has)).le
  have hh : 0 ≤ high a s :=
    div_nonneg (mul_nonneg (J_pos ha).le (sqrt_nonneg _)) hs.le
  have hid : high a s ^ 2 * s ^ 2 = J a ^ 2 - exp (-(2 * a)) * Q s := by
    rw [high, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hs.ne'), mul_pow, sq_sqrt hsq,
      Q_exp ha, exp_neg]
    have hj := J_pos ha
    field_simp
    ring
  have hb : B p q s < a ↔ exp (-(2 * a)) < Z p q s := by
    rw [← lt_log_iff_exp_lt (Z_pos hp hp' hq hq' s), B]
    constructor <;> intro h <;> linarith only [h]
  have hz := Z_height p q hs
  rw [(K_eq hs).mpr he] at hz
  rw [← sq_lt_sq₀ (abs_nonneg _) hh, sq_abs, ← mul_lt_mul_iff_left₀ (sq_pos_of_pos hs),
    hid, hb, ← mul_lt_mul_iff_left₀ (b := exp (-(2 * a))) (Q_pos hs), hz]
  constructor <;> intro h <;> linarith only [h]

theorem B_cont (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    Continuous (B p q) := by
  have hz : Continuous (Z p q) := by
    unfold Z factor
    apply Continuous.div₀
    · fun_prop
    · fun_prop
    · exact fun _ => (exp_pos _).ne'
  exact (hz.log (fun t => (Z_pos hp hp' hq hq' t).ne')).neg.div_const 2

/-- If `L s < 1 - p - q`, then `K p q s < 1`, so an actual positive-argument
height test gives the sign directly. -/
theorem sign_small (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hv : Valid (1 - p - q) |p - q|) (hs : 0 < s) (ht : 2 * s < mode p q)
    (hl : L s < 1 - p - q) : K p q s < J (B p q s) := by
  obtain ⟨a, ha, has, he⟩ := aux_ivt hs (by linarith) hl
  have hb := (height_iff hp hp' hq hq' ha has he).mp (hv a s ha has he)
  rw [(K_eq hs).mpr he]
  exact J_anti (B_pos hp hp' hq hq' hs ht).le ha.le hb

/-- When `K ≥ 1`, the desired sign cannot hold before the mode. Such a tilt
would force an earlier zero, which is itself a forbidden equality in a
positive-argument height test. -/
theorem sign_all (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hm : p + q < 1) (hv : Valid (1 - p - q) |p - q|)
    (hs : 0 < s) (ht : 2 * s < mode p q) : K p q s < J (B p q s) := by
  by_cases hl : L s < 1 - p - q
  · exact sign_small hp hp' hq hq' hv hs ht hl
  have hu₀ : L 0 < (1 - p - q) / 2 := by rw [L_zero]; linarith
  have hu₁ : (1 - p - q) / 2 < L s := by linarith
  obtain ⟨u, hu, hue⟩ := intermediate_value_Ioo hs.le L_cont.continuousOn ⟨hu₀, hu₁⟩
  have ht' : 2 * u < mode p q := by linarith [hu.2]
  have hsmall := sign_small hp hp' hq hq' hv hu.1 ht' (by linarith)
  by_contra hcontr
  have hfail := le_of_not_gt hcontr
  have hc : Continuous (fun t => K p q t - J (B p q t)) := by
    have hk : Continuous (K p q) := X_cont.sub (continuous_const.mul continuous_id)
    exact hk.sub (J_cont.comp (B_cont hp hp' hq hq'))
  obtain ⟨v, hv', he⟩ := intermediate_value_Icc hu.2.le hc.continuousOn
    ⟨(sub_neg.mpr hsmall).le, sub_nonneg.mpr hfail⟩
  have hvp := hu.1.trans_le hv'.1
  have ht'' : 2 * v < mode p q := by linarith [hv'.2]
  have hb := B_pos hp hp' hq hq' hvp ht''
  have hkv : K p q v = J (B p q v) := sub_eq_zero.mp he
  have hj : J v < J (B p q v) := by
    rw [← hkv, K, J]
    linarith [mul_pos (add_pos hp hq) hvp]
  have hbv := (J_anti.lt_iff_gt hvp.le hb.le).mp hj
  have hev := (K_eq hvp).mp hkv
  exact (lt_irrefl _) ((height_iff hp hp' hq hq' hb hbv hev).mp (hv _ _ hb hbv hev))

end SignAux
open SignAux

theorem interval_iff {p q : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q)
    (hq' : q < 1) (hm : p + q < 1) :
    intervalTest p q ↔ Valid (1 - p - q) |p - q| := by
  constructor
  · intro h a s ha has he
    have hs := ha.trans has
    apply (height_iff hp hp' hq hq' ha has he).mpr
    by_cases ht : 2 * s < mode p q
    · have hd := (sign_iff hp hp' hq hq' hs ht).mp (h _ (by positivity) ht)
      rw [(K_eq hs).mpr he] at hd
      exact (J_anti.lt_iff_gt ha.le (B_pos hp hp' hq hq' hs ht).le).mp hd
    · have hz := le_of_not_gt (mt (before_mode hp hp' hq hq' hs).mpr ht)
      have hl := log_nonneg hz
      unfold B
      linarith
  · intro hv t ht ht'
    have hs : 0 < t / 2 := by positivity
    have he : 2 * (t / 2) = t := by ring
    have hu : 2 * (t / 2) < mode p q := by rw [he]; exact ht'
    have hd := (sign_iff hp hp' hq hq' hs hu).mpr
      (sign_all hp hp' hq hq' hm hv hs hu)
    rwa [he] at hd

end Tilt
end

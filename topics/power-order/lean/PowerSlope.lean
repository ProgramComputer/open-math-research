import PowerBase

/-! Secant slopes normalized at the right endpoint, for both exponent ranges. -/

noncomputable section
namespace PowerOrder

/-- Slope of the secant from `t` to `1` on the power curve. -/
def S (p t : ℝ) : ℝ := (1 - t ^ p) / (1 - t)

lemma S_pos {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (ht' : t < 1) : 0 < S p t := by
  have h := Real.rpow_lt_rpow ht ht' hp
  rw [Real.one_rpow] at h
  exact div_pos (sub_pos.mpr h) (sub_pos.mpr ht')

lemma S_scale {p x z : ℝ} (hx : 0 ≤ x) (hxz : x < z) :
    S p (x / z) = (z ^ p - x ^ p) / (z ^ (p - 1) * (z - x)) := by
  have hz := hx.trans_lt hxz
  have hz' := Real.rpow_pos_of_pos hz p
  have hzx := sub_pos.mpr hxz
  unfold S
  rw [Real.div_rpow hx hz.le, Real.rpow_sub_one hz.ne']
  field_simp

/-- The relative rate of change of a power increment depends on its width only
through the reciprocal of the normalized slope. -/
lemma delta_deriv {p x a : ℝ} (hp : 0 < p) (hx : 0 < x) (ha : 0 < a) :
    HasDerivAt (fun t => delta p t a)
      (p / x * (1 - 1 / S p (x / (x + a))) * delta p x a) x := by
  have hxa : 0 < x + a := by positivity
  have hpos : 0 < (x + a) ^ p - x ^ p := delta_pos hp hx.le ha
  have hd := (((hasDerivAt_id' x).add_const a).rpow_const
    (p := p) (Or.inl hxa.ne')).sub (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne'))
  unfold delta
  rw [S_scale hx.le (lt_add_of_pos_right x ha)]
  convert hd using 1
  rw [Real.rpow_sub_one hxa.ne', Real.rpow_sub_one hx.ne']
  field_simp
  ring

end PowerOrder

import PowerEndpoints

/-! The three moving secants used in the concave case. -/

noncomputable section
namespace PowerOrder

private def logSec (p x z : ℝ) : ℝ :=
  Real.log (z^p - x^p) - Real.log (z-x)

private lemma logSec_deriv {p s u v : ℝ} {x z : ℝ → ℝ}
    (hp : 0 < p) (hx : 0 < x s) (hz : x s < z s)
    (hx' : HasDerivAt x u s) (hz' : HasDerivAt z v s) :
    HasDerivAt (fun r => logSec p (x r) (z r))
      (u * leftD p (x s) (z s) + v * rightD p (x s) (z s)) s := by
  have ha := sub_pos.mpr hz
  have hb := sub_pos.mpr (Real.rpow_lt_rpow hx.le hz hp)
  have h₁ := hx'.rpow_const (p := p) (Or.inl hx.ne')
  have h₂ := hz'.rpow_const (p := p) (Or.inl (hx.trans hz).ne')
  unfold logSec
  convert ((h₂.sub h₁).log hb.ne').sub ((hz'.sub hx').log ha.ne') using 1
  unfold leftD rightD
  simp only [Pi.sub_apply]
  ring

private def shift (p a b t y r : ℝ) : ℝ :=
  logSec p (t+a+r) (y+a+r) - logSec p (t+b) (t+a+r) - logSec p (y+r) (y+a)

private theorem shift_increases {p a b t y : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hb : 0 < b) (hab : b < a) (ht : 0 ≤ t) (hy : t < y) :
    shift p a b t y 0 ≤ shift p a b t y b := by
  have H (r : ℝ) (hr : r ∈ Set.Icc 0 b) :
      ∃ d, HasDerivAt (shift p a b t y) d r ∧ 0 ≤ d := by
    obtain ⟨hl, hu⟩ := hr
    have hX : 0 < t+a+r := by linarith
    have hXY : t+a+r < y+a+r := by linarith
    have hW : 0 < t+b := by linarith
    have hWX : t+b < t+a+r := by linarith
    have hZ : 0 < y+r := by linarith
    have hZV : y+r < y+a := by linarith
    have Dx := (hasDerivAt_id' r).const_add (t+a)
    have Dy := (hasDerivAt_id' r).const_add (y+a)
    have Dz := (hasDerivAt_id' r).const_add y
    have D₁ := logSec_deriv hp hX hXY Dx Dy
    have D₂ := logSec_deriv (s := r) (x := fun _ => t+b) (z := fun d => t+a+d) hp hW hWX (hasDerivAt_const r (t+b)) Dx
    have D₃ := logSec_deriv (s := r) (z := fun _ => y+a) hp hZ hZV Dz (hasDerivAt_const r (y+a))
    refine ⟨_, (D₁.sub D₂).sub D₃, ?_⟩
    have bound : -(1-p)/(2*(y+a)) ≤ -(1-p)/(2*(y+a+r)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp1.le) hl]
    linarith only [(endpoint_bounds hp hp1 hX hXY).2.2,
      (endpoint_bounds hp hp1 hW hWX).2.1, (endpoint_bounds hp hp1 hZ hZV).1, bound]
  have hm : MonotoneOn (shift p a b t y) (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) ?_ ?_ ?_
    · intro r hr
      exact (H r hr).choose_spec.1.continuousAt.continuousWithinAt
    · intro r hr
      exact (H r (interior_subset hr)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨d, hd, hn⟩ := H r (interior_subset hr)
      rwa [hd.deriv]
  exact hm (Set.left_mem_Icc.mpr hb.le) (Set.right_mem_Icc.mpr hb.le) hb.le

/-- Clearing the lengths of the three secants leaves only positive increments. -/
theorem three_secants {p a b t y : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hb : 0 < b) (hab : b < a) (ht : 0 ≤ t) (hy : t < y) :
    coeff p a b y * ((y+a)^p - (t+a)^p) * ((t+a+b)^p - (t+b)^p) ≤
    ((t+a)^p - (t+b)^p) * ((y+a+b)^p - (t+a+b)^p) := by
  have hs := shift_increases hp hp1 hb hab ht hy
  unfold shift logSec at hs
  simp only [add_zero, show y+a+b-(t+a+b) = y+a-(t+a) by ring,
    show t+a-(t+b) = a-b by ring, show y+a-(y+b) = a-b by ring,
    show t+a+b-(t+b) = a by ring, show y+a-y = a by ring] at hs
  have d₁ := sub_pos.mpr (Real.rpow_lt_rpow (show 0 ≤ t+a by linarith)
    (show t+a < y+a by linarith) hp)
  have d₂ := sub_pos.mpr (Real.rpow_lt_rpow (show 0 ≤ t+b by linarith)
    (show t+b < t+a by linarith) hp)
  have d₃ : 0 < (y+a)^p - y^p := delta_pos hp (ht.trans hy.le) (hb.trans hab)
  have d₄ := sub_pos.mpr (Real.rpow_lt_rpow (show 0 ≤ t+a+b by linarith)
    (show t+a+b < y+a+b by linarith) hp)
  have d₅ := sub_pos.mpr (Real.rpow_lt_rpow (show 0 ≤ t+b by linarith)
    (show t+b < t+a+b by linarith) hp)
  have d₆ := sub_pos.mpr (Real.rpow_lt_rpow (show 0 ≤ y+b by linarith)
    (show y+b < y+a by linarith) hp)
  unfold coeff delta
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ d₃]
  rw [← Real.log_le_log_iff (mul_pos (mul_pos d₆ d₁) d₅) (mul_pos (mul_pos d₂ d₄) d₃),
    Real.log_mul (mul_pos d₆ d₁).ne' d₅.ne', Real.log_mul d₆.ne' d₁.ne',
    Real.log_mul (mul_pos d₂ d₄).ne' d₃.ne', Real.log_mul d₂.ne' d₄.ne']
  linarith only [hs]

end PowerOrder

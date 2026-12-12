import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace CapCubic

def cubic (x : ℝ) : ℝ := 138645*x^3 - 234914*x^2 + 115577*x - 14808

private theorem continuous_cubic : Continuous cubic := by
  unfold cubic
  fun_prop

private theorem rootAsc {f : ℝ → ℝ} (hf : Continuous f) {l u : ℝ}
    (hlu : l < u) (hl : f l < 0) (hu : 0 < f u) :
    ∃ x ∈ Set.Ioo l u, f x = 0 := by
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hlu.le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f l) (f u) from ⟨hl.le, hu.le⟩)
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hx0⟩
  · intro h
    rw [← h] at hx0
    exact hl.ne hx0
  · intro h
    rw [h] at hx0
    exact hu.ne hx0.symm

private theorem rootDesc {f : ℝ → ℝ} (hf : Continuous f) {l u : ℝ}
    (hlu : l < u) (hl : 0 < f l) (hu : f u < 0) :
    ∃ x ∈ Set.Ioo l u, f x = 0 := by
  obtain ⟨x, hx, hx0⟩ := rootAsc hf.neg hlu (neg_neg_of_pos hl) (neg_pos_of_neg hu)
  exact ⟨x, hx, neg_eq_zero.mp hx0⟩

/-- The derivative numerator has three distinct roots in the stated rational brackets. -/
theorem factored :
    ∃ a ∈ Set.Ioo (1994781/10000000 : ℝ) (1994783/10000000),
    ∃ b ∈ Set.Ioo (5949846/10000000 : ℝ) (5949849/10000000),
    ∃ c ∈ Set.Ioo (8998930/10000000 : ℝ) (8998933/10000000),
      ∀ x, cubic x = 138645*(x-a)*(x-b)*(x-c) := by
  obtain ⟨a, ha, ha0⟩ := rootAsc continuous_cubic
    (show (1994781/10000000 : ℝ) < 1994783/10000000 by norm_num)
    (by norm_num [cubic]) (by norm_num [cubic])
  obtain ⟨b, hb, hb0⟩ := rootDesc continuous_cubic
    (show (5949846/10000000 : ℝ) < 5949849/10000000 by norm_num)
    (by norm_num [cubic]) (by norm_num [cubic])
  obtain ⟨c, hc, hc0⟩ := rootAsc continuous_cubic
    (show (8998930/10000000 : ℝ) < 8998933/10000000 by norm_num)
    (by norm_num [cubic]) (by norm_num [cubic])
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbc : b < c := by linarith [hb.2, hc.1]
  let q (x : ℝ) := 138645*(x^2+x*a+a^2) - 234914*(x+a) + 115577
  have hq (x : ℝ) : cubic x = (x-a)*q x := by
    unfold cubic at ha0 ⊢
    dsimp [q]
    linear_combination ha0
  have hqb : q b = 0 := by
    have he := hq b
    rw [hb0] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr (ne_of_gt hab))
  let l (x : ℝ) := 138645*(x+a+b)-234914
  have hl (x : ℝ) : q x = (x-b)*l x := by
    dsimp [q, l] at hqb ⊢
    linear_combination hqb
  have hlc : l c = 0 := by
    have he := hq c
    rw [hc0, hl] at he
    have h0 := (mul_eq_zero.mp he.symm).resolve_left
      (sub_ne_zero.mpr (ne_of_gt (hab.trans hbc)))
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (ne_of_gt hbc))
  have hlin (x : ℝ) : l x = 138645*(x-c) := by
    dsimp [l] at hlc ⊢
    linarith
  exact ⟨a, ha, b, hb, c, hc, fun x => by rw [hq, hl, hlin]; ring⟩

theorem nonpos_left {a b c x : ℝ} (hf : ∀ t, cubic t = 138645*(t-a)*(t-b)*(t-c))
    (hxa : x ≤ a) (hab : a ≤ b) (hbc : b ≤ c) : cubic x ≤ 0 := by
  rw [hf]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hxa))
      (sub_nonpos.mpr (hxa.trans hab)))
    (sub_nonpos.mpr (hxa.trans (hab.trans hbc)))

theorem nonneg_middle_left {a b c x : ℝ}
    (hf : ∀ t, cubic t = 138645*(t-a)*(t-b)*(t-c))
    (hax : a ≤ x) (hxb : x ≤ b) (hbc : b ≤ c) : 0 ≤ cubic x := by
  rw [hf]
  exact mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hax))
      (sub_nonpos.mpr hxb))
    (sub_nonpos.mpr (hxb.trans hbc))

theorem nonpos_middle_right {a b c x : ℝ}
    (hf : ∀ t, cubic t = 138645*(t-a)*(t-b)*(t-c))
    (hab : a ≤ b) (hbx : b ≤ x) (hxc : x ≤ c) : cubic x ≤ 0 := by
  rw [hf]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hab.trans hbx)))
      (sub_nonneg.mpr hbx)) (sub_nonpos.mpr hxc)

theorem nonneg_right {a b c x : ℝ}
    (hf : ∀ t, cubic t = 138645*(t-a)*(t-b)*(t-c))
    (hab : a ≤ b) (hbc : b ≤ c) (hcx : c ≤ x) : 0 ≤ cubic x := by
  rw [hf]
  exact mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (hab.trans (hbc.trans hcx))))
    (sub_nonneg.mpr (hbc.trans hcx))) (sub_nonneg.mpr hcx)

end CapCubic

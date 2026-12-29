import KGBlock
import KGTail
import Mathlib.Algebra.Order.Ring.Pow

/-! Rational slack in the comparison for a single explicitly defined discount. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section
namespace Bonus

lemma select_discount :
    ∃ g : ℝ, Discount g ∧ g*(1/(1-g))*U 1 (-64) = 64 ∧ 1/4 ≤ g^256 := by
  let u := U 1 (-64)
  have hu : 0 < u := u64_pos
  have hu' : u ≤ 1/4 := u64_le
  have hd : 0 < 64 + u := by positivity
  let g : ℝ := 64/(64+u)
  have hg : 0 < g := by unfold g; positivity
  have hg' : g < 1 := (div_lt_one hd).mpr (by linarith)
  have he : g*(64+u) = 64 := div_mul_cancel₀ _ hd.ne'
  refine ⟨g, ⟨hg,hg'⟩, ?_, ?_⟩
  · change g*(1/(1-g))*u = 64
    have : 0 < 1-g := sub_pos.mpr hg'
    field_simp
    linarith
  · have hl : 255/256 ≤ g := by
      apply (le_div_iff₀ hd).mpr
      linarith
    have hw := one_add_mul_le_pow (show -2 ≤ g-1 by linarith) 64
    rw [show (1:ℝ)+(g-1) = g by ring] at hw
    have hb : 3/4 ≤ g^64 := by push_cast at hw; linarith
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) hb 4
    rw [← pow_mul] at hh
    exact le_trans (by norm_num : (1:ℝ)/4 ≤ (3/4)^4) hh

lemma info_two : (info 2 256 : ℝ) = 64/129 := by
  have he := congrArg NNReal.toReal (info_eq (n := 2) (by decide) 256)
  change ((info 2 256 + ((2+256 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) at he
  push_cast at he
  linarith

private lemma payoff {s c a b v : ℝ} (hs : 0 < s)
    (hp : 160000 ≤ a * (b * v)) (hc : c ≤ 256) :
    0 < c * (s * (-(997/1000*64))) + a * b * (s*v) := by
  linarith only [hs,mul_le_mul_of_nonneg_left hp hs.le,mul_le_mul_of_nonneg_left hc hs.le]

set_option maxRecDepth 8192 in
lemma sampling_positive {g s : ℝ} (h : Discount g) (eq : g*(1/(1-g))*U 1 (-64) = 64)
    (hp : 1/4 ≤ g^256) (hs : 0 < s) (hv : s^2 = (info 2 256 : ℝ)) :
    0 < A g 256 * (-(s*(997/1000*64))) +
      g^256 * (1/(1-g)) * U (info 2 256) (-(s*(997/1000*64))) := by
  rw [← mul_neg, scale _ _ _ hs.le hv]
  have hgu : 64 ≤ (1/(1-g))*U 1 (-64) := by
    have hn : 0 ≤ (1/(1-g))*U 1 (-64) := mul_nonneg
      (div_nonneg zero_le_one h.gap.le) u64_pos.le
    rw [mul_assoc] at eq
    exact eq.ge.trans (mul_le_of_le_one_left hn h.lt.le)
  have h₁ : 640000 ≤ 1/(1-g)*U 1 (-(997/1000*64)) := by
    have hb := mul_le_mul_of_nonneg_left u64_shift (div_nonneg zero_le_one h.gap.le)
    linarith
  have h₂ : 160000 ≤ g^256*(1/(1-g)*U 1 (-(997/1000*64))) := by
    have hx := mul_le_mul hp h₁ (by norm_num) (by linarith)
    linarith
  have h₃ := a_count h 256
  push_cast at h₃
  exact payoff hs h₂ h₃

set_option maxRecDepth 8192 in
lemma lower_gi {g G : ℝ} (h : Discount g) (eq : g*(1/(1-g))*U 1 (-64) = 64)
    (hp : 1/4 ≤ g^256) (hf : ∀ l, G ≤ l ↔ ∀ t, V g (t+1) 2 (-l) = 0) :
    702/1000 * 64 < G := by
  let s := Real.sqrt (64/129)
  have hs : 0 < s := by unfold s; positivity
  have hv : s^2 = 64/129 := Real.sq_sqrt (by norm_num)
  have hc : 702/1000 < s*(997/1000) := by nlinarith
  let l := s*(997/1000*64)
  have hl : 702/1000 * 64 < l := by unfold l; linarith
  apply hl.trans
  by_contra! hh
  have hn (t : ℕ) :
      A g 256 * (-l) + g^256*A g t*U (info 2 256) (-l) ≤ 0 := by
    have hb := block h 256 t (n := 2) (by decide) (-l)
    rw [show 256+t=t+255+1 by omega, (hf l).mp hh (t+255)] at hb
    exact hb
  have ht := (((a_limit h).const_mul (g^256)).mul_const
    (U (info 2 256) (-l))).const_add (A g 256*(-l))
  have pos := sampling_positive h eq hp hs (hv.trans info_two.symm)
  have le := le_of_tendsto ht (Eventually.of_forall hn)
  exact (not_lt.mpr le) pos

end Bonus

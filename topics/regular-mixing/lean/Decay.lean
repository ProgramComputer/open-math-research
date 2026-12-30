import WindowShift

noncomputable section
namespace Mixing
open Finset

variable {a b r c x y : ℝ}

lemma damp (hb : 0 ≤ b) (hx : |x| ≤ y) : |b*x| ≤ b*y := by
  rw [abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left hx hb

lemma convolution (hb : 0 ≤ b) (hc : c*(r-b) = 1) {u v : ℝ}
    (hx : |x| ≤ c*u) (hv : |v| ≤ u) : |b*x + v| ≤ c*(u*r) := by
  refine (abs_add_le _ _).trans ?_
  linarith [damp hb hx, congrArg (fun t => t*u) hc]

/-- A slightly slower geometric sequence absorbs both sums of products.
The estimate also applies if the slopes coincide or vanish. -/
lemma stats (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a ≤ r) (hr' : b ≤ r)
    (hp : 0 ≤ c) (hc : c*(r-b) = 1) (k j : ℕ) :
    |prodW a b k j| ≤ r^k ∧ |difW a b k j| ≤ c*r^k ∧ |costW a b k j| ≤ c*(c*r^k) := by
  have hr0 := hb.trans hr'
  have hz (n : ℕ) : |prodW a b n 0| ≤ r^n ∧ |difW a b n 0| ≤ c*r^n ∧
      |costW a b n 0| ≤ c*(c*r^n) := by
    simp only [prodW, difW, costW, abs_zero, abs_of_nonneg (pow_nonneg hb n)]
    exact ⟨pow_le_pow_left₀ hb hr' n, by positivity, by positivity⟩
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => exact hz _
    | succ j => simp [prodW, difW, costW, hp, mul_self_nonneg]
  | succ k ih =>
    cases j with
    | zero => exact hz _
    | succ j =>
      obtain ⟨px, dx, sx⟩ := ih j
      rw [prodW, difW, costW, pow_succ]
      refine ⟨?_, convolution hb hc dx px, ?_⟩
      · rw [mul_comm (r^k)]
        exact (damp ha px).trans (mul_le_mul_of_nonneg_right hr (pow_nonneg hr0 k))
      · rw [← mul_assoc c (r^k) r]
        exact convolution hb hc sx dx

lemma unit_path (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (w : Policy) (k : ℕ) : 0 ≤ run a b 0 w k ∧ run a b 0 w k ≤ 1 := by
  induction k with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ n ih =>
    rw [run]
    cases w n
    · simp only [step, Bool.false_eq_true, ite_false]
      exact ⟨add_nonneg (sub_nonneg.mpr hb') (mul_nonneg hb ih.1),
        by linarith [mul_le_of_le_one_right hb ih.2]⟩
    · simp only [step, ite_true]
      exact ⟨mul_nonneg ha ih.1, (mul_le_of_le_one_right ha ih.2).trans ha'⟩

lemma drop_factor (hx : 0 ≤ x) (hx' : x ≤ 1) (y : ℝ) : |x*y| ≤ |y| := by
  rw [abs_mul, abs_of_nonneg hx]
  exact mul_le_of_le_one_left (abs_nonneg _) hx'

end Mixing
end

import Definitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace Tilt
open Real Set

theorem L_zero : L 0 = 0 := by simp [L]
theorem X_zero : X 0 = 1 := by simp [X]
theorem Q_zero : Q 0 = 1 := by simp [Q, X_zero]
theorem J_zero : J 0 = 1 := by simp [J, X_zero]

namespace HyperAux

/-- A convenient form of the mean value theorem with one endpoint at zero. -/
theorem rise {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hz : f 0 = 0) (hp : ∀ t, 0 < t → 0 < f' t) {u : ℝ} (hu : 0 < u) :
    0 < f u := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f f' hu hc.continuousOn
    (fun v _ => hf v)
  rw [hz, sub_zero, sub_zero] at he
  have h := hp t ht.1
  rw [he] at h
  exact (div_pos_iff_of_pos_right hu).mp h

/-- The numerator of the difference between coth and the reciprocal. -/
theorem num_pos {u : ℝ} (hu : 0 < u) : 0 < u * cosh u - sinh u := by
  refine rise (f := fun t => t * cosh t - sinh t)
    (f' := fun t => t * sinh t) ?_ (by simp) ?_ hu
  · intro t
    refine (((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)).congr_deriv ?_
    ring
  · exact fun t ht => mul_pos ht (sinh_pos_iff.mpr ht)

def first (u : ℝ) : ℝ :=
  u * (sinh u ^ 2 + cosh u ^ 2) + 2 * u - 3 * sinh u * cosh u

theorem first_pos {u : ℝ} (hu : 0 < u) : 0 < first u := by
  refine rise (f := first) (f' := fun t => 4 * sinh t * (t * cosh t - sinh t))
    ?_ (by simp [first]) ?_ hu
  · intro t
    have hs := hasDerivAt_sinh t
    have hc := hasDerivAt_cosh t
    have hi := hasDerivAt_id' t
    refine (((hi.mul ((hs.pow 2).add (hc.pow 2))).add
      (hi.const_mul 2)).sub ((hs.const_mul 3).mul hc)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linear_combination -2 * (cosh_sq_sub_sinh_sq t)
  · intro t ht
    exact mul_pos (mul_pos (by norm_num) (sinh_pos_iff.mpr ht)) (num_pos ht)

/-- Clearing the denominator in X + Q > 2 leaves this function. -/
theorem gap_pos {u : ℝ} (hu : 0 < u) :
    0 < u * sinh u * cosh u + u ^ 2 - 2 * sinh u ^ 2 := by
  refine rise (f := fun t => t * sinh t * cosh t + t ^ 2 - 2 * sinh t ^ 2)
    (f' := first) ?_ (by simp) (fun _ ht => first_pos ht) hu
  intro t
  have hs := hasDerivAt_sinh t
  have hc := hasDerivAt_cosh t
  have hi := hasDerivAt_id' t
  refine ((((hi.mul hs).mul hc).add (hi.pow 2)).sub
    ((hs.pow 2).const_mul 2)).congr_deriv ?_
  simp only [first, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

end HyperAux

variable {u : ℝ}

theorem X_eq (hu : 0 < u) : X u = u * cosh u / sinh u := by
  have hs := sinh_pos_iff.mpr hu
  unfold X L
  field_simp
  <;> ring

theorem Q_eq (hu : 0 < u) : Q u = (u / sinh u) ^ 2 := by
  have hs := sinh_pos_iff.mpr hu
  rw [Q, X_eq hu, div_pow, mul_pow, cosh_sq u, div_pow]
  field_simp
  <;> ring

theorem Q_pos (hu : 0 < u) : 0 < Q u := by
  rw [Q_eq hu]
  exact pow_pos (div_pos hu (sinh_pos_iff.mpr hu)) 2

theorem Q_lt_one (hu : 0 < u) : Q u < 1 := by
  have hs := sinh_pos_iff.mpr hu
  have ht : u / sinh u < 1 := (div_lt_one hs).mpr (self_lt_sinh_iff.mpr hu)
  rw [Q_eq hu]
  exact pow_lt_one₀ (div_pos hu hs).le ht (by norm_num)

theorem L_pos (hu : 0 < u) : 0 < L u := by
  have hs := sinh_pos_iff.mpr hu
  rw [L, sub_pos, div_lt_div_iff₀ hu hs]
  linarith [HyperAux.num_pos hu]

theorem L_lt_one (hu : 0 < u) : L u < 1 := by
  have hs := sinh_pos_iff.mpr hu
  have he : cosh u - sinh u < 1 := by
    rw [cosh_sub_sinh, exp_lt_one_iff]
    exact neg_lt_zero.mpr hu
  have h := mul_lt_mul_of_pos_left he hu
  unfold L
  field_simp
  linarith [self_lt_sinh_iff.mpr hu]

theorem X_gt_one (hu : 0 < u) : 1 < X u := by
  exact lt_add_of_pos_right _ (mul_pos hu (L_pos hu))

theorem J_pos (hu : 0 < u) : 0 < J u := by
  rw [J, sub_pos, X_eq hu, lt_div_iff₀ (sinh_pos_iff.mpr hu)]
  exact mul_lt_mul_of_pos_left (sinh_lt_cosh u) hu

theorem J_lt_one (hu : 0 < u) : J u < 1 := by
  unfold J X
  linarith [mul_lt_mul_of_pos_left (L_lt_one hu) hu]

theorem X_add_Q (hu : 0 < u) : 2 < X u + Q u := by
  have hs := sinh_pos_iff.mpr hu
  rw [X_eq hu, Q_eq hu]
  field_simp
  linarith [HyperAux.gap_pos hu]

theorem derivL (hu : 0 < u) : HasDerivAt L ((1 - Q u) / u ^ 2) u := by
  have hs := sinh_pos_iff.mpr hu
  refine (((hasDerivAt_cosh u).div (hasDerivAt_sinh u) hs.ne').sub
    ((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id' u) hu.ne')).congr_deriv ?_
  rw [Q_eq hu]
  field_simp
  linear_combination -(u ^ 2) * (cosh_sq_sub_sinh_sq u)

theorem derivX (hu : 0 < u) : HasDerivAt X ((X u - Q u) / u) u := by
  refine ((hasDerivAt_const u (1 : ℝ)).add
    ((hasDerivAt_id' u).mul (derivL hu))).congr_deriv ?_
  unfold X
  field_simp
  <;> ring

theorem derivQ (hu : 0 < u) : HasDerivAt Q (-2 * L u * Q u) u := by
  refine (((derivX hu).pow 2).sub ((hasDerivAt_id' u).pow 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold Q X
  field_simp
  <;> ring

theorem derivJ (hu : 0 < u) : HasDerivAt J (-(H u) * J u) u := by
  refine ((derivX hu).sub (hasDerivAt_id' u)).congr_deriv ?_
  unfold Q J H X
  field_simp
  <;> ring

namespace HyperAux

theorem L_lt_self (hu : 0 < u) : L u < u := by
  have hQ := Q_lt_one hu
  unfold Q at hQ
  have hx : X u < 1 + u^2 := by nlinarith [X_gt_one hu]
  unfold X at hx
  exact (mul_lt_mul_iff_right₀ hu).mp (by linarith)

theorem abs_bound (u : ℝ) : |L u| ≤ |u| := by
  rcases lt_trichotomy 0 u with h|h|h
  · rw [abs_of_pos (L_pos h), abs_of_pos h]
    exact (L_lt_self h).le
  · subst u
    simp [L_zero]
  · have hn := neg_pos.mpr h
    have he : L (-u) = -L u := by simp only [L, cosh_neg, sinh_neg, div_neg]; ring
    rw [← abs_neg (L u), ← he, abs_of_pos (L_pos hn), abs_of_neg h]
    exact (L_lt_self hn).le

end HyperAux

theorem L_cont : Continuous L := by
  refine continuous_iff_continuousAt.mpr ?_
  intro u
  by_cases hu : u = 0
  · subst u
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro v hv
    rw [Real.dist_eq, L_zero, sub_zero]
    rw [Real.dist_eq, sub_zero] at hv
    exact (HyperAux.abs_bound v).trans_lt hv
  · unfold L
    exact (continuous_cosh.continuousAt.div continuous_sinh.continuousAt
      (sinh_ne_zero.mpr hu)).sub (continuousAt_const.div continuousAt_id hu)

end Tilt
end

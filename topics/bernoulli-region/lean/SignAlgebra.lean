import TiltClaim
import Definitions

/-! Express the derivative test at a positive tilt `2 * s` in terms of `J`.
Writing the product as a polynomial in `exp (2 * s)` lets us use the same
quantities in the mode comparison and the height inequality. -/
noncomputable section
namespace Tilt.SignAux
open Real

def factor (p t : ℝ) := 1 - p + p * exp t

def Z (p q s : ℝ) := factor p (2 * s) * factor q (2 * s) / exp (2 * s)

def K (p q s : ℝ) := X s - (1 - p - q) * s

def B (p q s : ℝ) := -log (Z p q s) / 2

variable {p q s : ℝ}

theorem factor_pos (hp : 0 < p) (hp' : p < 1) (t : ℝ) : 0 < factor p t :=
  add_pos (sub_pos.mpr hp') (mul_pos hp (exp_pos t))

theorem Z_pos (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (s : ℝ) : 0 < Z p q s :=
  div_pos (mul_pos (factor_pos hp hp' _) (factor_pos hq hq' _)) (exp_pos _)

theorem before_mode (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hs : 0 < s) : 2 * s < mode p q ↔ Z p q s < 1 := by
  have h := div_pos (mul_pos (sub_pos.mpr hp') (sub_pos.mpr hq')) (mul_pos hp hq)
  have he : 0 < exp (2 * s) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  rw [mode, lt_log_iff_exp_lt h, lt_div_iff₀ (mul_pos hp hq), Z,
    div_lt_one (exp_pos _), ← mul_lt_mul_iff_left₀ he]
  unfold factor
  constructor <;> intro ht <;> linarith only [ht]

theorem B_pos (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hs : 0 < s) (ht : 2 * s < mode p q) : 0 < B p q s :=
  div_pos (neg_pos.mpr (log_neg (Z_pos hp hp' hq hq' s)
    ((before_mode hp hp' hq hq' hs).mp ht))) zero_lt_two

theorem J_exp (hs : 0 < s) : J s = 2 * s / (exp (2 * s) - 1) := by
  have hh := sinh_pos_iff.mpr hs
  have he : 0 < exp (2 * s) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hj : J s = s * (cosh s - sinh s) / sinh s := by
    unfold J X L
    field_simp
    ring
  rw [hj, cosh_sub_sinh, div_eq_div_iff hh.ne' he.ne', sinh_eq, exp_neg,
    show exp (2 * s) = exp s * exp s by rw [two_mul, exp_add]]
  field_simp

theorem Q_exp (hs : 0 < s) : Q s = J s ^ 2 * exp (2 * s) := by
  have he : 0 < exp (2 * s) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hj : J s * exp (2 * s) = X s + s := by
    have h := (eq_div_iff he.ne').mp (J_exp hs)
    unfold J at h ⊢
    linarith only [h]
  rw [sq (J s), mul_assoc, hj]
  unfold Q J
  ring

theorem K_exp (p q : ℝ) (hs : 0 < s) :
    K p q s = 2 * s / (exp (2 * s) - 1) + (p + q) * s := by
  rw [← J_exp hs]
  unfold J K
  ring

set_option maxHeartbeats 800000 in
theorem Z_height (p q : ℝ) (hs : 0 < s) :
    Z p q s * Q s = K p q s ^ 2 - (p - q) ^ 2 * s ^ 2 := by
  have he : 0 < exp (2 * s) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  rw [Q_exp hs, J_exp hs, K_exp p q hs]
  unfold Z factor
  field_simp
  ring

private theorem factor_deriv (p t : ℝ) : HasDerivAt (factor p) (p * exp t) t :=
  ((hasDerivAt_exp t).const_mul p).const_add (1 - p)

/-- First differentiate at the original tilt, before substituting `t = 2 * s`. -/
private theorem raw_deriv {t : ℝ} (ht : 0 < t) (hf : 0 < factor p t * factor q t) :
    t ^ 3 * deriv (g p q) t =
      t * ((p * exp t * factor q t + factor p t * (q * exp t)) /
        (factor p t * factor q t) + (p + q)) - 2 * log (factor p t * factor q t) := by
  have h₁ := ((factor_deriv p t).fun_mul (factor_deriv q t)).log hf.ne'
  have h₂ : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  have hg : HasDerivAt (g p q)
      ((((p * exp t * factor q t + factor p t * (q * exp t)) /
        (factor p t * factor q t) - (p + q)) * t ^ 2 -
        (log (factor p t * factor q t) - (p + q) * t) * (2 * t)) / (t ^ 2) ^ 2) t :=
    (h₁.fun_sub (hasDerivAt_const_mul (x := t) (p + q))).fun_div h₂ (pow_ne_zero _ ht.ne')
  rw [hg.deriv]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
private theorem centered_deriv (hs : 0 < s)
    (hf : 0 < factor p (2 * s) * factor q (2 * s)) :
    (2 * s) ^ 3 * deriv (g p q) (2 * s) =
      2 * (K p q s * (1 - 1 / Z p q s) - log (Z p q s)) := by
  have he : 0 < exp (2 * s) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  rw [raw_deriv (by positivity) hf, K_exp p q hs, Z, log_div hf.ne' (exp_pos _).ne', log_exp]
  have h₁ := left_ne_zero_of_mul hf.ne'
  have h₂ := right_ne_zero_of_mul hf.ne'
  field_simp
  unfold factor
  ring

theorem sign_iff (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hs : 0 < s) (ht : 2 * s < mode p q) :
    0 < deriv (g p q) (2 * s) ↔ K p q s < J (B p q s) := by
  have hz := Z_pos hp hp' hq hq' s
  have hb := B_pos hp hp' hq hq' hs ht
  have he : 0 < exp (2 * B p q s) - 1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hJ := (eq_div_iff he.ne').mp (J_exp hb)
  have heq : exp (2 * B p q s) = 1 / Z p q s := by
    rw [show 2 * B p q s = -log (Z p q s) by unfold B; ring, exp_neg, exp_log hz, one_div]
  rw [heq] at he hJ
  have hl : log (Z p q s) = -(J (B p q s) * (1 / Z p q s - 1)) := by
    rw [hJ]
    unfold B
    ring
  have hf := mul_pos (factor_pos hp hp' (2 * s)) (factor_pos hq hq' (2 * s))
  have hs3 : 0 < (2 * s) ^ 3 := by positivity
  rw [← mul_pos_iff_of_pos_left hs3, centered_deriv hs hf, hl,
    mul_pos_iff_of_pos_left zero_lt_two, ← mul_lt_mul_iff_left₀ (b := K p q s) he]
  constructor <;> intro h <;> linarith only [h]

end Tilt.SignAux
end

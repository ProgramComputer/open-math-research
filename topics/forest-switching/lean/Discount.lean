import Tree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Forest

theorem positive : 0 < rate := Real.log_pos (by norm_num)

theorem factor : Real.exp (-rate) = 1/2 := by
  rw [Real.exp_neg,rate,Real.exp_log (by norm_num : (0:ℝ) < 2),one_div]

theorem charge (s : State) : holding s = load s := by
  have hr : rate ≠ 0 := positive.ne'
  rw [holding, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hr),
    smul_eq_mul, integral_exp, mul_zero, mul_one, Real.exp_zero, factor]
  field_simp
  <;> ring

theorem rescale (s : State) (w : List Node) :
    cost s w * 2^w.length = 2 * (ticks s w:ℝ) := by
  induction w generalizing s with
  | nil => simp [ticks,cost]
  | cons j w ih =>
    rw [cost,charge,factor,ticks,List.length_cons,pow_succ]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [ih (serve s j)]

theorem cost_formula {w : List Node} (h : feasible start w) :
    cost start w = (ticks start w:ℝ) / 2048 := by
  have h1 := rescale start w
  rw [show w.length = 12 from (horizon h).trans (by rfl)] at h1
  linarith only [h1]

end Forest
end

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Real
namespace OpenMathResearch.WeightedCycles

/-- One uniform lower envelope for the binomial occupancy generating function. -/
theorem one_sub_exp_envelope {x : ℝ} (hx : 0 ≤ x) :
    (5/8 : ℝ) * min 1 x ≤ 1 - exp (-x) := by
  have base : exp (-1) ≤ (3/8 : ℝ) := by
    rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
    linarith only [exp_one_gt_d9]
  by_cases small : x ≤ 1
  · rw [min_eq_right small]
    have chord := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-1:ℝ))
      (sub_nonneg.mpr small) hx (by ring : 1-x+x=1)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, exp_zero] at chord
    nlinarith only [chord,mul_le_mul_of_nonneg_left base hx]
  · rw [min_eq_left (le_of_not_ge small)]
    have h := (exp_le_exp.mpr (by linarith : -x ≤ -1)).trans base
    linarith

/-- The transform error, relative to the worst possible envelope at rank q,
costs at most 1/120 as soon as n≥64 and 4q²≤n. -/
theorem rank_error_budget {n q : ℝ} (hn : 64 ≤ n) (hq : 0 < q) (hm : 4*q^2 ≤ n) :
    2*n*q*exp (-(n/q)) ≤ 1/120 := by
  have npos : 0 < n := by linarith
  have scale := Real.pow_div_factorial_le_exp (n/q) (show 0 ≤ n/q by positivity) 9
  norm_num [Nat.factorial] at scale
  have powers := pow_le_pow_left₀ (by positivity : 0 ≤ 4*q^2) hm 5
  have size := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) hn 3
  have big : (120*2*362880 : ℝ) ≤ 4^5 * n^3 := by nlinarith only [size]
  have bound : (120*2*362880 : ℝ)*q^10 ≤ n^8 := calc
    _ ≤ (4^5*n^3)*q^10 := mul_le_mul_of_nonneg_right big (by positivity)
    _ = (4*q^2)^5*n^3 := by ring
    _ ≤ n^5*n^3 := mul_le_mul_of_nonneg_right powers (by positivity)
    _ = _ := by ring
  have factor : 120*(2*n*q) ≤ (n/q)^9/362880 := by
    rw [div_pow]
    field_simp
    linarith only [bound]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith only [factor,scale]

end OpenMathResearch.WeightedCycles

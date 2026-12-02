import FrontModulusJoin
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- On the selected circle the square-root radius gain pays the complete
logarithmic numerator cost and leaves a factor strictly below 1/5000
after the common amplitude bound for both Fourier frequencies. -/
theorem intermediate_cauchy_decay {n k : ℕ} {r R a M : ℝ}
    (hn : 1000 ≤ n) (hk : 8 ≤ k) (asp : 100*k ≤ n)
    (hr : 0 < r) (hR : 0 < R) (ha : 48/25 ≤ a)
    (eqR : R^2 = r^2*(1+a/(k:ℝ)))
    (hM : M ≤ if 50 ≤ k then 32 else if 10 ≤ k then 60 else 65) :
    (10000:ℝ)^2*exp M*(r/R)^n < 1/5000 := by
  let b : ℝ := if 10 ≤ k then 87/100 else 17/20
  have K : (8:ℝ) ≤ k := by exact_mod_cast hk
  have K0 : (0:ℝ) < k := by linarith only [K]
  have N : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have N0 : (0:ℝ) < n := by linarith only [N]
  have X : 100 ≤ (n:ℝ)/k := (le_div_iff₀ K0).mpr (by exact_mod_cast asp)
  have tpos : (0:ℝ)<(k:ℝ)*25/48 := by positivity
  have mid := front_log_midpoint tpos
  rw [show 1/((k:ℝ)*25/48) = (48/25)/(k:ℝ) by field_simp] at mid
  have mono : log (1+(48/25)/(k:ℝ)) ≤ log (1+a/(k:ℝ)) := by
    apply log_le_log (by positivity)
    linarith only [div_le_div_of_nonneg_right ha K0.le]
  have loggain : 2*b/(k:ℝ) ≤ log (1+a/(k:ℝ)) := by
    apply le_trans _ (mid.trans mono)
    apply (div_le_div_iff₀ K0 (by positivity)).mpr
    by_cases big : 10 ≤ k
    · simp only [b,if_pos big]
      have K10 : (10:ℝ) ≤ k := by exact_mod_cast big
      linarith only [K10]
    · simp only [b,if_neg big]
      linarith only [K]
  have invsq : (r/R)^2 = (1+a/(k:ℝ))⁻¹ := by
    rw [div_pow,eqR]
    field_simp
  have logs : 2*log (r/R) = -log (1+a/(k:ℝ)) := by
    calc
      _ = log ((r/R)^2) := by rw [log_pow]; norm_num
      _ = _ := by rw [invsq,log_inv]
  have lograd : log (r/R) ≤ -(b/(k:ℝ)) := by
    rw [mul_div_assoc] at loggain
    linarith only [loggain,logs]
  have charge : M+27 ≤ b*((n:ℝ)/k) := by
    by_cases ten : 10 ≤ k
    · have h60 : M ≤ 60 := by
        split_ifs at hM <;> linarith only [hM]
      simp only [b,if_pos ten]
      linarith only [X,h60]
    · have k9 : (k:ℝ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
      have x111 : 110 ≤ (n:ℝ)/k := (le_div_iff₀ K0).mpr (by linarith only [k9,N])
      have h65 : M ≤ 65 := by split_ifs at hM <;> linarith only [hM]
      simp only [b,if_neg ten]
      linarith only [x111,h65]
  have exponent : M+(n:ℝ)*log (r/R) ≤ -27 := by
    have scale := mul_le_mul_of_nonneg_left lograd N0.le
    rw [show (n:ℝ)* -(b/(k:ℝ)) = -(b*(n/k)) by ring] at scale
    linarith only [scale,charge]
  have e27 : (500000000000:ℝ) < exp 27 := by
    have a' := pow_lt_pow_left₀ (show (2717/1000:ℝ) < exp 1 by linarith only [exp_one_gt_d9])
      (by norm_num) (by decide : 27 ≠ 0)
    have z : (exp 1)^27 = exp 27 := by rw [←exp_nat_mul]; norm_num
    rw [z] at a'
    exact (by norm_num : (500000000000:ℝ) < (2717/1000)^27).trans a'
  have finalBound : (10000:ℝ)^2*exp (-27) < 1/5000 := by
    rw [exp_neg,←div_eq_mul_inv]
    apply (div_lt_iff₀ (exp_pos _)).mpr
    linarith only [e27]
  have id : exp M*(r/R)^n = exp (M+(n:ℝ)*log (r/R)) := by
    rw [exp_add,exp_nat_mul,exp_log (div_pos hr hR)]
  rw [mul_assoc,id]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr exponent) (by norm_num)).trans_lt finalBound

#print axioms intermediate_cauchy_decay
end OpenMathResearch.LongCycleExcedances

import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances
open Real Finset

/-- A central coefficient ratio below six leaves a geometric factor of
less than 1/150 per outward step. At the first five ranks an elevenfold
ratio suffices because the integer sample size is at least 1000. -/
theorem intermediate_rank_decay {n h : ℕ} (hn : 1000 ≤ n) (hh : 0 < h)
    (hcen : (h:ℝ)+1 ≤ (153/400:ℝ)*sqrt (n:ℝ)) {r : ℝ}
    (hsmall : h ≤ 5 → r ≤ 11) (hbig : 6 ≤ h → r ≤ 6) :
    r*exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150 := by
  let s := (n:ℝ)/((h:ℝ)+1)^2
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < ((h:ℝ)+1)^2 := by positivity
  have hexp : 150*r < exp s := by
    by_cases low : h ≤ 5
    · have hmax : (h:ℝ)+1 ≤ 6 := by exact_mod_cast (show h+1 ≤ 6 by omega)
      have hs : (9:ℝ) ≤ s := by
        apply (le_div_iff₀ hp).mpr
        have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ h+1) hmax 2
        nlinarith only [sq,hn']
      have e := sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤9) 12
      norm_num [sum_range_succ,Nat.factorial] at e
      exact lt_of_lt_of_le (by linarith only [hsmall low,e]) (exp_le_exp.mpr hs)
    · have hs : (341/50:ℝ) ≤ s := by
        apply (le_div_iff₀ hp).mpr
        have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ h+1) hcen 2
        rw [mul_pow,sq_sqrt (by positivity)] at sq
        nlinarith only [sq,hn']
      have e := sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤341/50) 16
      norm_num [sum_range_succ,Nat.factorial] at e
      exact lt_of_lt_of_le (by linarith only [hbig (by omega),e]) (exp_le_exp.mpr hs)
  change r*exp (-s) < _
  rw [exp_neg,←div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  linarith only [hexp]

#print axioms intermediate_rank_decay
end OpenMathResearch.LongCycleExcedances

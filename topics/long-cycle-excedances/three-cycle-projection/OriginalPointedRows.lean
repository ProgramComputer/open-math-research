import PointedCycleExp
import RepositoryScaledCycleProfile
import LongCycleBounds.BandMoments

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Finset OpenMathResearch.LongCycleExcedances LongCycleBounds.Band
open scoped PowerSeries

/-- Pointing the original cycle-set exponential by row size distinguishes a
cycle and leaves an unordered collection of other cycles. -/
theorem original_pointed_permutation_row {k : ℕ} (hk : 2 ≤ k) (x r : ℝ) (n : ℕ) :
    let F := scaledCycleLog r (fun a => cycleMoment a x) k
    (n:ℂ)*((r:ℂ)^n*(normalizedEnumerator n k x:ℂ)/(n.factorial:ℂ)) =
      ∑ j ∈ range (n/k), PowerSeries.coeff n (cyclePoint F * F^j)/(j.factorial:ℂ) := by
  dsimp only
  rw [←original_scaled_cycle_profile_exp hk x r n]
  exact pointed_truncated_cycle_exp _ _ _

/-- A marked cycle has twice the scaled Eulerian moment in the original
cycle formula, with zero coefficients at all forbidden lengths. -/
theorem original_pointed_cycle_coeff {k : ℕ} (hk : 2 ≤ k) (x r : ℝ) (m : ℕ) :
    PowerSeries.coeff m (cyclePoint (scaledCycleLog r (fun a => cycleMoment a x) k)) =
      if k ≤ m then 2*(scaledMoment r (-Real.exp (-x)) m:ℂ) else 0 := by
  rw [coeff_cyclePoint,scaledCycleLog,PowerSeries.coeff_mk]
  by_cases hm : k ≤ m
  · simp only [if_pos hm,cycleMoment,scaledMoment]
    push_cast
    have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hfac : (m.factorial:ℂ) = (m:ℂ)*((m-1).factorial:ℂ) := by
      exact_mod_cast (Nat.mul_factorial_pred (show m ≠ 0 by omega)).symm
    rw [hfac]
    field_simp [hm', show ((m-1).factorial:ℂ) ≠ 0 by exact_mod_cast (m-1).factorial_ne_zero]
  · simp [hm]

theorem two_companion_coeff (F Q : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (Q*F^2) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1),
        PowerSeries.coeff i F * PowerSeries.coeff j F * PowerSeries.coeff (n-i-j) Q := by
  rw [show Q*F^2=F*(F*Q) by ring,PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i _
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

#print axioms original_pointed_permutation_row
#print axioms original_pointed_cycle_coeff
#print axioms two_companion_coeff
end RepositoryQuotientAudit

import OriginalPointedRows
import FirstCycleCoefficients
import TwoCycleRow

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real Finset OpenMathResearch.LongCycleExcedances LongCycleBounds.Band
open scoped PowerSeries

/-- A cycle of forbidden length has zero moment in the exponential formula. -/
def allowedCycleMoment (k : ℕ) (r t : ℝ) (m : ℕ) : ℝ :=
  if k ≤ m then scaledMoment r t m else 0

theorem original_unmarked_cycle_coeff {k : ℕ} (hk : 2 ≤ k) (x r : ℝ) (m : ℕ) :
    PowerSeries.coeff m (scaledCycleLog r (fun a => cycleMoment a x) k) =
      ((2*allowedCycleMoment k r (-exp (-x)) m/(m:ℝ):ℝ):ℂ) := by
  have h := original_pointed_cycle_coeff hk x r m
  rw [coeff_cyclePoint] at h
  by_cases hm : k ≤ m
  · rw [if_pos hm] at h
    rw [allowedCycleMoment,if_pos hm]
    push_cast
    apply (eq_div_iff (by exact_mod_cast (show m ≠ 0 by omega) : (m:ℂ) ≠ 0)).mpr
    rwa [mul_comm]
  · simp [scaledCycleLog,allowedCycleMoment,hm]

/-- The original size-pointed row as a polynomial in physical moments through
the first four-cycle transition. Zero extension implements all cutoff tests. -/
theorem original_four_term_row {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ 4*k)
    (x r : ℝ) :
    let t := -exp (-x)
    let A := allowedCycleMoment k r t
    let B (i : ℕ) := 2*A i/(i:ℝ)
    twoCycleNormalizedRow k n r t = A n +
      (∑ i ∈ range (n+1), B i * A (n-i)) +
      (∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), B i * B j * A (n-i-j))/2 +
      (if n=4*k then A k*(B k)^3 else 0)/6 := by
  dsimp only
  let t := -exp (-x)
  let A := allowedCycleMoment k r t
  let B (i : ℕ) := 2*A i/(i:ℝ)
  let F := scaledCycleLog r (fun a => cycleMoment a x) k
  let Q := cyclePoint F
  have hf (m : ℕ) : PowerSeries.coeff m F = (B m:ℂ) :=
    original_unmarked_cycle_coeff hk x r m
  have hq (m : ℕ) : PowerSeries.coeff m Q = ((2*A m:ℝ):ℂ) := by
    have h := original_pointed_cycle_coeff hk x r m
    by_cases hm : k ≤ m <;> simpa [Q,F,A,t,allowedCycleMoment,hm] using h
  have hF : VanishesBelow k F := by
    intro i hi
    simp [F,scaledCycleLog,hi.not_ge]
  have hQ : VanishesBelow k Q := by
    intro i hi
    change PowerSeries.coeff i (cyclePoint F) = 0
    rw [coeff_cyclePoint,hF _ hi,mul_zero]
  have hh := original_pointed_permutation_row hk x r n
  change _ = ∑ j ∈ range (n/k), PowerSeries.coeff n (Q*F^j)/(j.factorial:ℂ) at hh
  rw [pointed_four_terms (by omega : 0<k) hQ hF (by omega),first_fourth_cycle hQ hF hn,
    two_companion_coeff] at hh
  have oneComp : PowerSeries.coeff n (Q*F) = ∑ i ∈ range (n+1),
      PowerSeries.coeff i F * PowerSeries.coeff (n-i) Q := by
    rw [mul_comm,PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [oneComp] at hh
  simp only [hf,hq] at hh
  have fac : (n.factorial:ℝ) = (n:ℝ)*((n-1).factorial:ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (show n ≠ 0 by omega)).symm
  have scale : (n:ℝ)*(r^n*normalizedEnumerator n k x/(n.factorial:ℝ)) =
      2*twoCycleNormalizedRow k n r t := by
    rw [fac]
    unfold twoCycleNormalizedRow normalizedEnumerator
    change (n:ℝ)*(r^n*((LongCycles.enumerator n k).eval t/(1-t)^n)/((n:ℝ)*((n-1).factorial:ℝ))) = _
    have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [nz,show ((n-1).factorial:ℝ) ≠ 0 by exact_mod_cast (n-1).factorial_ne_zero]
  have hreal := congrArg Complex.re hh
  simp only [←Complex.ofReal_natCast,←Complex.ofReal_pow,←Complex.ofReal_mul,
    ←Complex.ofReal_div,←Complex.ofReal_sum,←Complex.ofReal_add,←Complex.ofReal_ofNat,
    Complex.add_re,Complex.ofReal_re] at hreal
  have single : (∑ i ∈ range (n+1), B i*(2*A (n-i))) =
      2*(∑ i ∈ range (n+1), B i*A (n-i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have double : (∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), B i*B j*(2*A (n-i-j))) =
      2*(∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), B i*B j*A (n-i-j)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [single,double] at hreal
  change twoCycleNormalizedRow k n r t = A n + (∑ i ∈ range (n+1), B i*A (n-i)) +
    (∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), B i*B j*A (n-i-j))/2 +
    (if n=4*k then A k*(B k)^3 else 0)/6
  rw [←mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),←scale,hreal]
  by_cases h : n=4*k
  · simp only [if_pos h,←Complex.ofReal_div,Complex.ofReal_re]
    ring
  · simp only [if_neg h,zero_div,Complex.zero_re]
    ring

#print axioms original_four_term_row
end RepositoryQuotientAudit

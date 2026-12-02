import LowAspectRowBudget
import IntermediateColorLower

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances

/-- The literal old coefficient absorbs the mesh error with room for the
shifted-successor estimate. Central tests have the sharper 57/100 allowance. -/
theorem original_low_aspect_increment_budgets_of_size (sharp : Bool) {n k p q : ℕ}
    (hn : (if sharp then 3300 else 1000) ≤ n) (hN : n ≤ 10000) (hl : 2*k ≤ n) (hu : n ≤ 4*k)
    (hp : 4*p^2 ≤ n) (hq : 0 < q) (hc : q ≤ ⌊(7/20:ℝ)*sqrt n⌋₊+1) :
    let α := (enumerator n k).coeff q/(q:ℝ)^n
    let B := (p:ℝ)/((n:ℝ)+1)+(57/100)/sqrt (k:ℝ)+1/1000000
    0 < α ∧ 1/1000000 < (1/1000)*α ∧ B < (if sharp then 67/100 else 72/100)*α ∧
      (p ≤ ⌊(7/20:ℝ)*sqrt n⌋₊ → q ≤ ⌊(7/20:ℝ)*sqrt n⌋₊ → B < (if sharp then 57/100 else 59/100)*α) := by
  let D := 1+(8/3:ℝ)*((k:ℝ)*q/n)
  let α := (enumerator n k).coeff q/(q:ℝ)^n
  let B := (p:ℝ)/((n:ℝ)+1)+(57/100)/sqrt (k:ℝ)+1/1000000
  have hmin : 1000 ≤ n := by cases sharp <;> simp at hn <;> omega
  have hD : 0 < D := by dsimp [D]; positivity
  have low := original_intermediate_front_alpha_lower_at_rank_from_two
    hmin hN hq hl (show n ≤ 21*k by omega) hc
  change 99/(100*D) ≤ α at low
  have hα := (div_pos (by norm_num : (0:ℝ) < 99) (mul_pos (by norm_num) hD)).trans_le low
  have lower : 99/100 ≤ α*D := by
    have e := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 100) hD)).mp low
    linarith only [e]
  have pay {C : ℝ} (hC : 0 ≤ C) (cost : B*D < C*(99/100)) : B < C*α := by
    apply (mul_lt_mul_iff_left₀ hD).mp
    simpa only [mul_assoc] using cost.trans_le (mul_le_mul_of_nonneg_left lower hC)
  have realN : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have sqrtCap : sqrt (n:ℝ) ≤ 100 := (sqrt_le_iff).mpr ⟨by norm_num, by exact_mod_cast hN⟩
  have fq : (⌊(7/20:ℝ)*sqrt n⌋₊:ℝ) ≤ 7/20*sqrt n := Nat.floor_le (by positivity)
  have qR : (q:ℝ) ≤ 36 := by
    have h : (q:ℝ) ≤ (⌊(7/20:ℝ)*sqrt n⌋₊:ℝ)+1 := by exact_mod_cast hc
    linarith only [fq,sqrtCap,h]
  have kr : (k:ℝ)/n ≤ 1/2 := (div_le_iff₀ realN).mpr (by
    have h : 2*(k:ℝ) ≤ n := by exact_mod_cast hl
    linarith only [h])
  have cap : D ≤ 49 := by
    dsimp only [D]
    have e := mul_le_mul kr qR (Nat.cast_nonneg (α:=ℝ) q) (by norm_num : (0:ℝ) ≤ 1/2)
    rw [show (k:ℝ)/n*q=(k:ℝ)*q/n by ring] at e
    linarith only [e]
  have tiny : 1/1000000 < (1/1000)*α := by
    have e := mul_le_mul_of_nonneg_left cap hα.le
    linarith only [e,lower]
  have costs := low_aspect_row_budgets_of_size sharp hn hN hl hu hp hc
  exact ⟨hα,tiny,pay (by cases sharp <;> norm_num) costs.1,
    fun a b => pay (by cases sharp <;> norm_num) (costs.2 a b)⟩

theorem original_low_aspect_increment_budgets {n k p q : ℕ}
    (hn : 3300 ≤ n) (hN : n ≤ 10000) (hl : 2*k ≤ n) (hu : n ≤ 4*k)
    (hp : 4*p^2 ≤ n) (hq : 0 < q) (hc : q ≤ ⌊(7/20:ℝ)*sqrt n⌋₊+1) :
    let α := (enumerator n k).coeff q/(q:ℝ)^n
    let B := (p:ℝ)/((n:ℝ)+1)+(57/100)/sqrt (k:ℝ)+1/1000000
    0 < α ∧ 1/1000000 < (1/1000)*α ∧ B < (67/100)*α ∧
      (p ≤ ⌊(7/20:ℝ)*sqrt n⌋₊ → q ≤ ⌊(7/20:ℝ)*sqrt n⌋₊ → B < (57/100)*α) :=
  original_low_aspect_increment_budgets_of_size true hn hN hl hu hp hq hc

#print axioms original_low_aspect_increment_budgets_of_size
#print axioms original_low_aspect_increment_budgets
end RepositoryQuotientAudit

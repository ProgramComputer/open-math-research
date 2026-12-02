import TwoCycleMomentBounds

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real LongCycleBounds.Band

def cycleTableBudget (n m : ℕ) (weighted : Bool) : ℚ :=
  let d := 96*m/n
  ((⌈(10^7:ℚ)*twoCycleBudget d weighted⌉ : ℤ) : ℚ)/10^7

private theorem original_budget_rounds_up (n m : ℕ) (w : Bool) :
    (twoCycleBudget (96*m/n) w:ℝ) ≤ (cycleTableBudget n m w:ℝ) := by
  have h := Int.le_ceil ((10^7:ℚ)*twoCycleBudget (96*m/n) w)
  have hq : twoCycleBudget (96*m/n) w ≤ cycleTableBudget n m w := by
    unfold cycleTableBudget
    linarith only [h]
  exact Rat.cast_le.mpr hq

/-- The original moment and its actual successor contrast obey the same
degree-indexed budget tables used by the rational determinant checks. -/
theorem three_cycle_physical {n m : ℕ} (hn : 251 ≤ n) (hcomp : n ≤ 4*m)
    {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ) (ha : 6/5 ≤ (n:ℝ)*sin θ^2) (α : ℝ) :
    let r := π/sin θ
    let M := scaledMoment r (-exp (-(r*cos θ)))
    |M m-cos ((m:ℝ)*θ)| ≤ (cycleTableBudget n m false:ℝ) ∧
    |twoCycleContrast (sin (α+θ)/sin θ) (sin α/sin θ) M m-cos (α-(m:ℝ)*θ)| ≤
      (cycleTableBudget n m true:ℝ) := by
  let d := 96*m/n
  have hn₀ : 0 < n := by omega
  have hd : 3 ≤ d := (Nat.le_div_iff_mul_le hn₀).mpr (by omega)
  have hprod : d*n ≤ 96*m := Nat.div_mul_le_self _ _
  have hr : d*251 ≤ d*n := Nat.mul_le_mul_left d hn
  have hlen : 2*d ≤ m := by omega
  obtain ⟨hw,hv⟩ := two_cycle_moment_bounds hd hlen hprod hS hC ha α
  exact ⟨hw.trans (original_budget_rounds_up n m false),
    hv.trans (original_budget_rounds_up n m true)⟩

#print axioms three_cycle_physical
end OpenMathResearch.LongCycleExcedances

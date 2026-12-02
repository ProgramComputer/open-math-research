import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset
open scoped PowerSeries

/-- Mark one of the labels in the coefficient of a power series. -/
def cyclePoint (F : ℂ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.derivative ℂ F * PowerSeries.X

theorem coeff_cyclePoint (F : ℂ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (cyclePoint F) = (n:ℂ)*PowerSeries.coeff n F := by
  cases n with
  | zero => simp [cyclePoint,PowerSeries.coeff_mul]
  | succ n =>
    rw [cyclePoint,←pow_one (PowerSeries.X : ℂ⟦X⟧),PowerSeries.coeff_mul_X_pow,
      PowerSeries.coeff_derivative,Nat.cast_succ,mul_comm]

theorem cyclePoint_pow (F : ℂ⟦X⟧) (j : ℕ) :
    cyclePoint (F^(j+1)) =
      PowerSeries.C (R:=ℂ) ((j:ℂ)+1) * (cyclePoint F * F^j) := by
  rw [cyclePoint,PowerSeries.derivative_pow, Nat.add_sub_cancel,cyclePoint]
  simp only [map_add,map_natCast,map_one,Nat.cast_succ]
  ring

/-- The exponential formula with one distinguished cycle. The cutoff on
the number of cycles can be chosen separately at each row. -/
theorem pointed_truncated_cycle_exp (F : ℂ⟦X⟧) (n J : ℕ) :
    (n:ℂ)*(∑ h ∈ range (J+1), PowerSeries.coeff n (F^h)/(h.factorial:ℂ)) =
      ∑ j ∈ range J, PowerSeries.coeff n (cyclePoint F * F^j)/(j.factorial:ℂ) := by
  have step (j : ℕ) :
      (n:ℂ)*(PowerSeries.coeff n (F^(j+1))/((j+1).factorial:ℂ)) =
        PowerSeries.coeff n (cyclePoint F * F^j)/(j.factorial:ℂ) := by
    rw [←mul_div_assoc,←coeff_cyclePoint,cyclePoint_pow,PowerSeries.coeff_C_mul,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have hj : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp [hj,show (j.factorial:ℂ) ≠ 0 by exact_mod_cast j.factorial_ne_zero]
  induction J with
  | zero =>
    cases n <;> simp
  | succ J ih =>
    rw [sum_range_succ _ (J+1),sum_range_succ (fun j => PowerSeries.coeff n (cyclePoint F * F^j)/(j.factorial:ℂ)) J,mul_add,ih,step]

#print axioms coeff_cyclePoint
#print axioms cyclePoint_pow
#print axioms pointed_truncated_cycle_exp
end OpenMathResearch.LongCycleExcedances

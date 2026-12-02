import EndpointArithmetic
import BinomialMixtureContraction
import Mathlib.Tactic

namespace OpenMathResearch.FiniteIncrement
open Finset LongCycleExcedances

private theorem fold_add (l : List ℕ) (f : ℕ → ℕ) (a : ℕ) :
    l.foldl (fun total j => total + f j) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- A uniform interior mesh, indexed from zero so that it is empty at rank one. -/
noncomputable def physicalGrid (p n d : ℕ) : ℝ :=
  binomialMixture (range (p-1)) (fun i => ((i:ℝ)+1)/p) (fun _ => 1) n d

theorem physicalGrid_eq_integer {p n d : ℕ} (hp : 0 < p) (hd : d ≤ n) :
    physicalGrid p n d = (gridNumerator n p d : ℝ)/(p:ℝ)^n := by
  have hpR : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have sumEq (m : ℕ) (f : ℕ → ℕ) : ((List.range m).map f).sum = ∑ j ∈ range m, f j := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [gridNumerator, fold_add, zero_add, sumEq, ← Nat.choose_eq_descFactorial_div_factorial]
  unfold physicalGrid binomialMixture
  push_cast
  simp only [one_mul, mul_sum, sum_div]
  apply sum_congr rfl
  intro i hi
  have range_i := mem_range.mp hi
  have le : i+1 ≤ p := by omega
  have eq : 1-((i:ℝ)+1)/p = (p-(i+1):ℝ)/p := by field_simp
  have diff := Nat.cast_sub (R:=ℝ) le
  simp only [Nat.cast_add, Nat.cast_one] at diff
  rw [colorLoad, eq, diff, div_pow, div_pow]
  have total : (p:ℝ)^n = (p:ℝ)^d * (p:ℝ)^(n-d) := by rw [←pow_add, Nat.add_sub_of_le hd]
  rw [total]
  field_simp

theorem physicalGrid_later_le {n N p : ℕ} (hp : 0 < p) (order : N ≤ n) {M : ℝ}
    (start : ∀ d ≤ N, physicalGrid p N d ≤ M) :
    ∀ d ≤ n, physicalGrid p n d ≤ M := by
  apply binomial_mixture_peak_nonincrease _ _ _ (fun _ _ => zero_le_one) _ order start
  intro i hi
  have h := mem_range.mp hi
  have P : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  refine ⟨by positivity, (div_le_one P).mpr ?_⟩
  exact_mod_cast (show i + 1 ≤ p by omega)

#print axioms physicalGrid_later_le
end OpenMathResearch.FiniteIncrement

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset PowerSeries
open scoped PowerSeries

def finiteCoeffMass (N : ℕ) (F : ℂ⟦X⟧) : ℝ :=
  ∑ i ∈ range (N+1), ‖coeff i F‖

/-- Once all but one factor are chosen, the remaining degree is fixed. -/
theorem marked_coeff_mul_bound {F G : ℂ⟦X⟧} {n N : ℕ} (hn : n ≤ N) {δ : ℝ}
    (hδ : 0 ≤ δ) (mark : ∀ i ≤ N, ‖coeff i G‖ ≤ δ) :
    ‖coeff n (F*G)‖ ≤ finiteCoeffMass N F * δ := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i ∈ range (n+1), ‖coeff i F‖*δ := by
      apply sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (mark _ (by omega)) (norm_nonneg _)
    _ ≤ ∑ i ∈ range (N+1), ‖coeff i F‖*δ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      exact fun i _ _ => mul_nonneg (norm_nonneg _) hδ
    _ = _ := (sum_mul ..).symm

/-- Mark a regular factor in the difference from the all-cutoff product.
The bound for the marked coefficient uses a supremum over its degree. -/
theorem marked_regular_product {ι : Type*} (S : Finset ι) (N : ℕ)
    (F G : ι → ℂ⟦X⟧) (m δ : ι → ℝ)
    (hm : ∀ i ∈ S, 1 ≤ m i) (hd : ∀ i ∈ S, 0 ≤ δ i)
    (reg : ∀ i ∈ S, ∀ j ≤ N, ‖coeff j (F i-G i)‖ ≤ δ i)
    (old : ∀ T ⊆ S, finiteCoeffMass N (∏ i ∈ T, F i) ≤ ∏ i ∈ T, m i)
    (atom : ∀ i ∈ S, finiteCoeffMass N (G i) ≤ m i) :
    ∀ j ≤ N, ‖coeff j ((∏ i ∈ S, F i)-(∏ i ∈ S, G i))‖ ≤
      (∑ i ∈ S, δ i)*(∏ i ∈ S, m i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have sub : T ⊆ insert i T := subset_insert _ _
    have hpos : 0 ≤ ∏ a ∈ T, m a := prod_nonneg (fun a ha => (hm a (sub ha)).trans' zero_le_one)
    have hsum : 0 ≤ ∑ a ∈ T, δ a := sum_nonneg (fun a ha => hd a (sub ha))
    have hle := ih (fun a ha => hm a (sub ha)) (fun a ha => hd a (sub ha))
      (fun a ha => reg a (sub ha)) (fun T' h' => old T' (h'.trans sub))
      (fun a ha => atom a (sub ha))
    intro j hj
    rw [prod_insert hi,prod_insert hi,prod_insert hi,sum_insert hi]
    rw [show F i*(∏ a ∈ T, F a)-G i*(∏ a ∈ T, G a) =
      (∏ a ∈ T, F a)*(F i-G i) + G i*((∏ a ∈ T, F a)-(∏ a ∈ T, G a)) by ring,map_add]
    apply (norm_add_le ..).trans
    have h1 := (marked_coeff_mul_bound hj (hd i (mem_insert_self ..)) (reg i (mem_insert_self ..))).trans
      (mul_le_mul_of_nonneg_right (old T sub) (hd i (mem_insert_self ..)))
    have h2 := (marked_coeff_mul_bound (F:=G i) hj (mul_nonneg hsum hpos) hle).trans
      (mul_le_mul_of_nonneg_right (atom i (mem_insert_self ..)) (mul_nonneg hsum hpos))
    apply (add_le_add h1 h2).trans
    have h := mul_le_mul_of_nonneg_right (hm i (mem_insert_self ..)) (mul_nonneg hpos (hd i (mem_insert_self ..)))
    linarith only [h]

#print axioms marked_coeff_mul_bound
#print axioms marked_regular_product
end OpenMathResearch.LongCycleExcedances

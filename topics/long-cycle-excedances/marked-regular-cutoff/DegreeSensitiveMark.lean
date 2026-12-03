import MarkedCoefficientComparison
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Polynomial
open private Dominates dominates_mul dominates_prod from MarkedCoefficientComparison

private theorem dominates_add_at {N : ℕ} {F G : PowerSeries ℂ} {P Q : ℝ[X]}
    (hf : Dominates N F P) (hg : Dominates N G Q) : Dominates N (F+G) (P+Q) := by
  intro t ht
  rw [map_add,coeff_add]
  exact (norm_add_le ..).trans (add_le_add (hf _ ht) (hg _ ht))

/-- Mark one non-cutoff primitive, retaining the exact residual degree.
The separate-polynomial envelopes are allowed to depend on the pole. -/
theorem degree_sensitive_mark {ι : Type*} [DecidableEq ι] (S : Finset ι) (N : ℕ)
    (F G : ι → PowerSeries ℂ) (P R : ι → ℝ[X])
    (hf : ∀ q ∈ S, ∀ t ≤ N, ‖PowerSeries.coeff t (F q)‖ ≤ (P q).coeff t)
    (hg : ∀ q ∈ S, ∀ t ≤ N, ‖PowerSeries.coeff t (G q)‖ ≤ (P q).coeff t)
    (hr : ∀ q ∈ S, ∀ t ≤ N, ‖PowerSeries.coeff t (F q-G q)‖ ≤ (R q).coeff t) :
    ∀ t ≤ N, ‖PowerSeries.coeff t ((∏ q ∈ S, F q)-(∏ q ∈ S, G q))‖ ≤
      (∑ q ∈ S, R q*(∏ v ∈ S.erase q, P v)).coeff t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    have incl : T ⊆ insert q T := subset_insert _ _
    have hprod := dominates_prod T N F P (fun j hj => hf j (incl hj))
    have hrec := ih (fun j hj => hf j (incl hj)) (fun j hj => hg j (incl hj))
      (fun j hj => hr j (incl hj))
    have h1 := dominates_mul (N:=N) (hr q (mem_insert_self ..)) hprod
    have h2 := dominates_mul (N:=N) (hg q (mem_insert_self ..)) hrec
    have hsplit : (∑ j ∈ insert q T, R j*∏ v ∈ (insert q T).erase j, P v) =
        R q*(∏ v ∈ T,P v) + P q*(∑ j ∈ T,R j*∏ v ∈ T.erase j,P v) := by
      rw [sum_insert hq,erase_insert hq,mul_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      have hne : q ≠ j := by rintro rfl; exact hq hj
      rw [erase_insert_of_ne hne,prod_insert (fun hh => hq (mem_erase.mp hh).2)]
      ring
    intro t ht
    rw [hsplit,prod_insert hq,prod_insert hq]
    rw [show F q*(∏ j ∈ T, F j)-G q*(∏ j ∈ T, G j) =
      (F q-G q)*(∏ j ∈ T,F j) + G q*((∏ j ∈ T,F j)-(∏ j ∈ T,G j)) by ring]
    exact dominates_add_at h1 h2 _ ht

#print axioms degree_sensitive_mark
end OpenMathResearch.LongCycleExcedances

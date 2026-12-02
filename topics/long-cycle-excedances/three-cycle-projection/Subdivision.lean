import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset

/-- Cut each of n cells into G pieces, then collect them in G equal bins. -/
def commonSubdivision (n G : ℕ) : Fin n × Fin G ≃ Fin G × Fin n :=
  (finProdFinEquiv.trans (finCongr (Nat.mul_comm n G))).trans finProdFinEquiv.symm

theorem commonSubdivision_first {n G : ℕ} (i : Fin n) (r : Fin G) :
    ((commonSubdivision n G (i,r)).1 : ℕ) = (r.val+G*i.val)/n := rfl

/-- A bin can replace all the values landing there at exactly its normalized weight. -/
theorem commonSubdivision_sum {n G : ℕ} (f : Fin n → ℝ) (C : Fin G → ℝ)
    (h : ∀ i r, f i ≤ C (commonSubdivision n G (i,r)).1) :
    (G:ℝ)*(∑ i, f i) ≤ (n:ℝ)*(∑ a, C a) := by
  have hsum := sum_le_sum (s:=univ) (fun (p : Fin n × Fin G) _ => h p.1 p.2)
  have hperm := (commonSubdivision n G).sum_comp (fun (q : Fin G × Fin n) => C q.1)
  rw [hperm] at hsum
  simpa only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_sum] using hsum

#print axioms commonSubdivision_first
#print axioms commonSubdivision_sum
end OpenMathResearch.LongCycleExcedances

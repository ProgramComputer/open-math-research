import PackingGeometry
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
Alexandersson, RealRooted #2646, Two-row ladders, cap three.
This specification uses the unordered finite set of all legal column encodings.
It does not refer to the enumerator, the recurrence or a root-induction theorem.
-/
noncomputable section
namespace LadderStatement
open Polynomial LadderThree

def count (s : Finset Packing) : ℝ[X] := ∑ p ∈ s, X ^ p.flatten.length

def claim : Prop :=
  ∃ S : ℕ → Finset Packing,
    (∀ n p, p ∈ S n ↔ LegalPacking n emptyFrontier p) ∧
    ∀ n : ℕ, 1 ≤ n →
      ∃ (r : Fin n → ℝ) (s : Fin (n+1) → ℝ),
        (count (S n)).natDegree = n ∧ (count (S (n+1))).natDegree = n+1 ∧
        StrictAnti r ∧ StrictAnti s ∧ (∀ i, r i < 0) ∧ (∀ i, s i < 0) ∧
        (count (S n)).roots = (Finset.univ.image r).val ∧
        (count (S (n+1))).roots = (Finset.univ.image s).val ∧
        ∀ i : Fin n, s i.succ < r i ∧ r i < s i.castSucc

end LadderStatement

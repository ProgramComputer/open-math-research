import Sides
import Voting

/-! At a profile with every voter at site zero, the outcome identifies
the first site in each group's actual range. A single exceptional voter
can recover this site when the rest of that group are at site two. -/
noncomputable section
namespace TwoFacility.Lower
open Finset
variable {X : Type} {a b : ℕ}

structure StarData (L : Geometry X) (z : X) (ε : ℝ) : Prop where
  strict : ∀ u i j, L.d u (L.leaf i) = L.d u (L.leaf j) → i = j
  rich : Vote.Rich (fun x k => L.d x (L.leaf k))
  center : ∀ i, L.d z (L.leaf i) = 1 + i.val * ε
  one : ∀ i, 1 ≤ L.d z (L.leaf i)
  two : ∀ {i j}, i ≠ j → 2 ≤ L.d (L.leaf i) (L.leaf j)
  climb : ∀ {i j}, i < j → L.d z (L.leaf i) < L.d z (L.leaf j)
  rank : ∀ {k i j}, i < j → k ≠ j → L.d (L.leaf k) (L.leaf i) < L.d (L.leaf k) (L.leaf j)

namespace Geometry
variable (L : Geometry X)

def fixed (a : ℕ) : Fin a → X := fun _ => L.leaf 0
def test (z : X) (i : Fin a) (j : Fin a) : X := if j = i then z else L.leaf 2

theorem site_zero (k : C) (hk : k ≠ 0) : 0 < k := by revert k; decide
theorem site_one (k : C) (hk : k ≠ 0) (hk1 : k ≠ 1) : 1 < k := by revert k; decide

theorem select {z : X} {ε : ℝ} (A : StarData L z ε)
    (f : (Fin a → X) → C) (hf : L.honest f)
    (hr : ∀ t : C, t ≠ 0 → t ∈ Set.range f) :
    (f (L.fixed a) = 0 ∨ f (L.fixed a) = 1) ∧
    ∃ i, f (L.test z i) = f (L.fixed a) := by
  have hm : ∃ p : C, (p = 0 ∨ p = 1) ∧ p ∈ Set.range f ∧
      ∀ k, k ∈ Set.range f → k ≠ p → p < k := by
    by_cases he : 0 ∈ Set.range f
    · exact ⟨0,Or.inl rfl,he,fun k _ hk => site_zero k hk⟩
    · exact ⟨1,Or.inr rfl,hr 1 (by decide),fun k hk ht =>
        site_one k (fun e => he (e ▸ hk)) ht⟩
  obtain ⟨p,hp,hpr,hl⟩ := hm
  let d := fun x i => L.d x (L.leaf i)
  have he : f (L.fixed a) = p :=
    Vote.unanimity d f hf A.strict p hpr _ (fun _ k hk h =>
      A.rank (hl k hk h) (ne_of_lt (lt_of_le_of_lt (by rcases hp with rfl | rfl <;> decide : (0:C) ≤ p) (hl k hk h))))
  rw [he]
  obtain ⟨i,hi⟩ := Vote.decisive d f hf A.strict A.rich p 2 hpr
    (hr _ (by decide)) (by rcases hp with rfl | rfl <;> decide) ⟨3,hr _ (by decide),by rcases hp with rfl | rfl <;> decide,by decide⟩
  refine ⟨hp,i,hi _ ?_ ?_⟩
  · intro k hk h
    simpa [test,d] using A.climb (hl k hk h)
  · intro j hj k hk h h2
    simpa [test,hj,d] using A.rank (hl k hk h) (Ne.symm h2)

end Geometry
end TwoFacility.Lower
end

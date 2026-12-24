import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Independent statement of the finite Ramsey estimate

Use one index for each edge copy. The maps p and q give its endpoints
in either order. No triangle-cover or conflict-graph implementation
enters the specification.
-/
namespace RamseyCover
open Finset
universe u v

def Claim : Prop :=
  ∀ (V : Type v) (E : Type u) (S : Finset E) (p q : E → V),
  (∀ e ∈ S, p e ≠ q e) →
  let joins := fun e a b => (p e = a ∧ q e = b) ∨ (p e = b ∧ q e = a)
  let tri := fun e f g => ∃ a b c, joins e a b ∧ joins f b c ∧ joins g c a
  ∀ (t : ℕ),
  (∀ C : Finset E, C ⊆ S →
    (∀ e ∈ S, ∀ f ∈ S, ∀ g ∈ S, tri e f g → e ∈ C ∨ f ∈ C ∨ g ∈ C) →
    t ≤ C.card) →
  ∀ (d : ℕ) (w : E → ℕ), 0 < d →
  (∀ e ∈ S, ∀ f ∈ S, ∀ g ∈ S, tri e f g → d ≤ w e + w f + w g) →
  ∃ Q : Finset E, Q ⊆ S ∧ t ≤ 2 * Q.card ∧
    ∃ R : E → E → Prop,
     (∀ e ∈ Q, ¬ R e e) ∧
     (∀ e ∈ Q, ∀ f ∈ Q, R e f → R f e) ∧
     (∀ e ∈ Q, ∀ f ∈ Q, ∀ g ∈ Q, R e f → R f g → ¬R g e) ∧
     (∀ I : Finset E, I ⊆ Q → (∀ e ∈ I, ∀ f ∈ I, ¬R e f) →
       4 * d * t + d * I.card ≤ 8 * ∑ e ∈ S, w e)
end RamseyCover

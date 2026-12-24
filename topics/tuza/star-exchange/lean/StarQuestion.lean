import TuzaGraph

/-! Standalone specification of the necessary condition. Coordinates are graph
edges in the union of the two endpoint stars after deletion of their common edge.
The distance counts distinct coordinates, without duplicating an edge. -/
namespace Tuza
open Finset

def coordinates {V : Type} [DecidableEq V] (u v : V) (P : Family V) : Edges V :=
  (used P).filter fun e => u ∈ e ∨ v ∈ e

def Changed {V : Type} [DecidableEq V] (u v : V) (P Q : Family V) : Edges V :=
  (coordinates u v P \ coordinates u v Q) ∪ (coordinates u v Q \ coordinates u v P)

/-- A minimum counterexample forces incompatible exchange at every tip. -/
def TwoStarClaim : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Edges V), MinimalFailure G →
    ∀ u v x : V, u ≠ v → u ≠ x → v ≠ x →
      ({u,v} : Finset V) ∈ G → ({u,x} : Finset V) ∈ G → ({v,x} : Finset V) ∈ G →
      let H := G.erase {u,v}
      (∃ P, Opt H P ∧ {u,x} ∈ used P ∧ {v,x} ∉ used P) ∧
      (∃ Q, Opt H Q ∧ {u,x} ∉ used Q ∧ {v,x} ∈ used Q) ∧
      ∀ P Q, Opt H P → Opt H Q → {u,x} ∈ used P → {v,x} ∉ used P →
        {u,x} ∉ used Q → 4 ≤ (Changed u v P Q).card

end Tuza

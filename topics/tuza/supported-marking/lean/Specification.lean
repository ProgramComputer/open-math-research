import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sym

/-!
# Specification of the supported bound, independent of the proof modules

All graphs are finite and simple. The comparison checks every maximum
packing. The parameters count members of this particular packing.
-/

namespace SupportedCover
noncomputable section
open scoped Classical
universe u

/-- Statement including the two threshold implications. No proof declarations
occur in the definitions of edge, packing or alternative triangle. -/
def Claim : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (P : Finset (Finset V)),
    let edges := fun (t : Finset V) => t.sym2.filter (fun e => ¬ e.IsDiag)
    let packing := fun (Q : Finset (Finset V)) =>
      (∀ t ∈ Q, G.IsNClique 3 t) ∧
        ∀ t ∈ Q, ∀ u ∈ Q, ∀ e ∈ edges t, e ∈ edges u → t = u
    let blue := P.biUnion edges
    let alt := fun (t u : Finset V) =>
      G.IsNClique 3 u ∧ ∃ e ∈ edges t, edges u ∩ blue = {e}
    let k := P.card
    let a := (P.filter (fun t => ∃ u, alt t u)).card
    let r := (P.filter (fun t => ∃ u w, alt t u ∧ alt t w ∧ u ≠ w)).card
    G.CliqueFree 4 → packing P → (∀ Q, packing Q → Q.card ≤ k) →
      ∃ C : Finset (Sym2 V), C ⊆ blue ∧ (∀ e ∈ C, e ∈ G.edgeSet) ∧
        (∀ i j l, G.Adj i j → G.Adj i l → G.Adj j l →
          s(i,j) ∈ C ∨ s(i,l) ∈ C ∨ s(j,l) ∈ C) ∧
        C.card ≤ 3 * k - a - r ∧ (k ≤ a+r → C.card ≤ 2*k) ∧
        (k < a+r → C.card < 2*k)

end
end SupportedCover

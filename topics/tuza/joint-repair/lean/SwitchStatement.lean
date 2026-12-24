import TuzaLean.LinkStats

/-!
Specification without the switch construction. Replace twice C by
S - 4J, where S is the score of the maximizing configuration. A source
is required when it is a nonlink or is a private link.
-/
namespace TuzaUniform.Specification
open Tuza

universe u v
open scoped Classical

def switchStatement : Prop :=
  ∀ {V : Type u} {I : Type v} [Fintype V] [Fintype I] {G : SimpleGraph V}
    {O A P B : Finset (Finset V)} {ref : I × Bool → Bool},
    ScoreOptimal G O A P → ∀ F : TetraFamily G O A B I, F.outcome ref = A ∪ P →
    ∃ C : Finset (Sym2 V),
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      C.card ≤ 2 * Fintype.card I + 2 * (faceScore G O A (A ∪ P) - 4 * Fintype.card I) ∧
      ∀ q ∈ P, TwoBlue G O q →
        (q ∉ Boundary.links G O A P ∨ q ∈ privateLinks G O A (A ∪ P)) →
        ∀ W, FreePage G O A P q W → ∃ e ∈ C, e ∈ triangleEdges G W

end TuzaUniform.Specification

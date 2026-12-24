import TuzaLean.Final

namespace TuzaJoint

open Tuza Tuza.FaceStats
open scoped Classical
universe u

/-- The two stages of Theorem 2 for any greedy grouping. After maximizing
the four packing counts we keep the first two packings fixed when maximizing
the face score. With 2C = S - 4J in the paper, 2J + 4C = 2S - 6J.
Here C and D denote the two sets of graph edges. Natural subtraction in
the second cost gives the positive part of the difference T - σ. -/
def StageStatement : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {O A P : Finset (Finset V)}
    {gs : List (Sym2 V × Finset (Finset V))} {τ J : ℕ},
    ScoreOptimal G O A P → CoverNumber G τ →
    GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs →
    (privateHinges G O A P gs).card = J →
    ∃ C D : Finset (Sym2 V),
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      (∀ e ∈ D, e ∈ G.edgeSet) ∧
      C.card + (P.filter (TwoBlue G O)).card + cp G O A P + v G O A P + 6 * J ≤
        3 * (A.card + P.card) + 2 * faceScore G O A (A ∪ P) + u G O A P ∧
      (∀ W, G.IsNClique 3 W → Disjoint (triangleEdges G W) C →
        ∃ L g f e, Threat G O A P L W g f e ∧ e ∉ edges G (Boundary.links G O A P)) ∧
      D.card ≤ 2 * (alpha G O A P τ - (t G O P - sigma G O A P)) ∧
      Cover G (C ∪ D)

end TuzaJoint

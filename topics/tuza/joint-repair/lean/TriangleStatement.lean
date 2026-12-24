import TuzaLean.Parameters

/-!
Independent statement of the coefficient 3378/1273. Only adjacency,
unordered vertex pairs, finite vertex sets and their cardinalities enter
the statement. No extremum or packing and cover definitions are used in
its formulation. The equivalence below connects it to the graph numbers.
-/
namespace TuzaUniform.Specification

universe u
open scoped Classical

/-- Some family of triangles has no edge shared by two distinct members.
Some set of graph edges meets every triangle. Their sizes obey the stated
bound. These witnesses need not themselves be extremal. -/
def Intended : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    ∃ (P : Finset (Finset V)) (C : Finset (Sym2 V)),
      (∀ T ∈ P, ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ T = {a,b,c}) ∧
      (∀ T ∈ P, ∀ U ∈ P, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a ∈ U → b ∈ U → T = U) ∧
      (∀ e ∈ C, ∃ a b, G.Adj a b ∧ e = s(a,b)) ∧
      (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
        s(a,b) ∈ C ∨ s(a,c) ∈ C ∨ s(b,c) ∈ C) ∧
      1273 * C.card ≤ 3378 * P.card

variable {V : Type u} {G : SimpleGraph V}

theorem packing_iff (P : Finset (Finset V)) :
    Tuza.Packing G P ↔
      (∀ T ∈ P, ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ T = {a,b,c}) ∧
      (∀ T ∈ P, ∀ U ∈ P, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a ∈ U → b ∈ U → T = U) := by
  constructor
  · intro h
    refine ⟨fun T ht => SimpleGraph.is3Clique_iff.mp (h.1 T ht), ?_⟩
    intro T ht U hu a ha b hb hn h₁ h₂
    have adj := (h.1 T ht).isClique ha hb hn
    by_contra hne
    exact h.2 T ht U hu hne s(a,b) (G.mem_edgeSet.mpr adj)
      (by simp [Tuza.Supports, Sym2.mem_iff, ha, hb])
      (by simp [Tuza.Supports, Sym2.mem_iff, h₁, h₂])
  · rintro ⟨triples, unique⟩
    refine ⟨fun T ht => SimpleGraph.is3Clique_iff.mpr (triples T ht), ?_⟩
    intro T ht U hu hn e
    refine Sym2.inductionOn e fun a b he hT hU => ?_
    exact hn (unique T ht U hu a (hT a (Sym2.mem_mk_left _ _))
      b (hT b (Sym2.mem_mk_right _ _)) (G.mem_edgeSet.mp he).ne
      (hU a (Sym2.mem_mk_left _ _)) (hU b (Sym2.mem_mk_right _ _)))

theorem cover_iff (C : Finset (Sym2 V)) :
    Tuza.Cover G C ↔
      (∀ e ∈ C, ∃ a b, G.Adj a b ∧ e = s(a,b)) ∧
      (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
        s(a,b) ∈ C ∨ s(a,c) ∈ C ∨ s(b,c) ∈ C) := by
  constructor
  · intro h
    constructor
    · intro e
      refine Sym2.inductionOn e fun a b he => ⟨a,b,G.mem_edgeSet.mp (h.1 _ he),rfl⟩
    · intro a b c hab hac hbc
      obtain ⟨e, he, hT⟩ := h.2 {a,b,c}
        (SimpleGraph.is3Clique_iff.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩)
      revert he hT
      refine Sym2.inductionOn e fun x y he hT => ?_
      have hx := hT x (Sym2.mem_mk_left _ _)
      have hy := hT y (Sym2.mem_mk_right _ _)
      have hn := (G.mem_edgeSet.mp (h.1 _ he)).ne
      have hs : s(x,y) = s(a,b) ∨ s(x,y) = s(a,c) ∨ s(x,y) = s(b,c) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hx hy ⊢
        grind
      rcases hs with hs | hs | hs
      · exact .inl (hs ▸ he)
      · exact .inr (.inl (hs ▸ he))
      · exact .inr (.inr (hs ▸ he))
  · rintro ⟨valid, hit⟩
    constructor
    · intro e he
      obtain ⟨a,b,hab,rfl⟩ := valid e he
      exact G.mem_edgeSet.mpr hab
    · intro T ht
      obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
      rcases hit a b c hab hac hbc with h | h | h <;>
        exact ⟨_,h,by simp [Tuza.Supports, Sym2.mem_iff]⟩

/-- Taking a minimum cover and a maximum packing supplies the direct
witnesses. Conversely every witness pair bounds these same extrema. -/
theorem numbers_iff :
    (∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      1273 * Tuza.triangleCoverNumber G ≤ 3378 * Tuza.trianglePackingNumber G) ↔ Intended.{u} := by
  constructor
  · intro h V _ G
    obtain ⟨P,hp,ep⟩ := (Tuza.trianglePackingNumber_spec G).1
    obtain ⟨C,hc,ec⟩ := (Tuza.triangleCoverNumber_spec G).1
    obtain ⟨triples,unique⟩ := (packing_iff P).mp hp
    obtain ⟨valid,hit⟩ := (cover_iff C).mp hc
    exact ⟨P,C,triples,unique,valid,hit,by rw [ep,ec]; exact h G⟩
  · intro h V _ G
    obtain ⟨P,C,triples,unique,valid,hit,hsize⟩ := h G
    have hp := (Tuza.trianglePackingNumber_spec G).2 P ((packing_iff P).mpr ⟨triples,unique⟩)
    have hc := (Tuza.triangleCoverNumber_spec G).2 C ((cover_iff C).mpr ⟨valid,hit⟩)
    exact (Nat.mul_le_mul_left 1273 hc).trans (hsize.trans (Nat.mul_le_mul_left 3378 hp))

theorem from_numbers
    (bound : ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      1273 * Tuza.triangleCoverNumber G ≤ 3378 * Tuza.trianglePackingNumber G) :
    Intended.{u} := numbers_iff.mp bound

end TuzaUniform.Specification

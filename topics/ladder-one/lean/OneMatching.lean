import OneStatement
import OneRows
import SixUnion

namespace OneLadder
open Polynomial
open scoped Classical

private def singletonEdge : Six.Edge ↪ Six.Piece where
  toFun e := {e}
  inj' := fun _ _ h => Finset.singleton_inj.mp h

private def singletons (m : Six.Piece) : Six.Packing := m.map singletonEdge

private theorem mem_singletons {m : Six.Piece} {a : Six.Piece} :
    a ∈ singletons m ↔ ∃ e ∈ m, ({e} : Six.Piece) = a :=
  Finset.mem_map

private theorem uses_singleton (e : Six.Edge) (v : Six.Site) :
    Six.usesSite {e} v ↔ Six.touches e v := by
  simp [Six.usesSite]

private theorem edges_singletons (m : Six.Piece) : Six.edges (singletons m) = m := by
  ext e
  constructor
  · intro he
    obtain ⟨a, ha, hea⟩ := Six.mem_edges.mp he
    obtain ⟨f, hf, rfl⟩ := mem_singletons.mp ha
    rwa [Finset.mem_singleton.mp hea]
  · intro he
    exact Six.mem_edges.mpr
      ⟨{e}, mem_singletons.mpr ⟨e, he, rfl⟩, Finset.mem_singleton_self e⟩

private theorem singleton_packing {n : ℕ} {m : Six.Piece}
    (hm : m ∈ (Six.grid n).powerset.filter CapOneStatement.IsMatching) :
    singletons m ∈ Six.boards 1 n := by
  obtain ⟨hsubset, hmatch⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := mem_singletons.mp ha
    exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
      (Finset.mem_powerset.mp hsubset he))
  · intro a ha
    obtain ⟨e, _, rfl⟩ := mem_singletons.mp ha
    exact Six.Connected.one e
  · intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := mem_singletons.mp ha
    obtain ⟨f, hf, rfl⟩ := mem_singletons.mp hb
    obtain ⟨v, huv, hvv⟩ := hab
    by_contra hne
    exact hmatch e he f hf (fun h => hne (congrArg (fun g => ({g} : Six.Piece)) h))
      v ⟨(uses_singleton e v).mp huv, (uses_singleton f v).mp hvv⟩
  · intro a ha
    obtain ⟨e, _, rfl⟩ := mem_singletons.mp ha
    simp

private theorem piece_is_singleton {p : Six.Packing} (hp : Six.Valid p)
    (hs : Six.Small 1 p) {a : Six.Piece} (ha : a ∈ p) :
    ∃ e, a = ({e} : Six.Piece) := by
  apply Finset.card_eq_one.mp
  exact le_antisymm (hs a ha) (Finset.card_pos.mpr (hp.1 a ha).nonempty)

private theorem packing_to_matching {n : ℕ} {p : Six.Packing}
    (hp : p ∈ Six.boards 1 n) :
    Six.edges p ∈ (Six.grid n).powerset.filter CapOneStatement.IsMatching ∧
      singletons (Six.edges p) = p := by
  obtain ⟨hsub, hv, hs⟩ := Finset.mem_filter.mp hp
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨a, ha, hea⟩ := Six.mem_edges.mp he
    exact Finset.mem_powerset.mp (Finset.mem_powerset.mp hsub ha) hea
  · intro e he f hf hne v hvf
    obtain ⟨a, ha, hea⟩ := Six.mem_edges.mp he
    obtain ⟨b, hb, hfb⟩ := Six.mem_edges.mp hf
    obtain ⟨a', rfl⟩ := piece_is_singleton hv hs ha
    obtain ⟨b', rfl⟩ := piece_is_singleton hv hs hb
    have hab := hv.2 {a'} ha {b'} hb ⟨v, ⟨e, hea, hvf.1⟩, ⟨f, hfb, hvf.2⟩⟩
    exact hne ((Finset.mem_singleton.mp hea).trans
      ((Finset.singleton_inj.mp hab).trans (Finset.mem_singleton.mp hfb).symm))
  · ext a
    constructor
    · intro ha
      obtain ⟨e, he, rfl⟩ := mem_singletons.mp ha
      obtain ⟨b, hb, heb⟩ := Six.mem_edges.mp he
      obtain ⟨f, rfl⟩ := piece_is_singleton hv hs hb
      rwa [Finset.mem_singleton.mp heb]
    · intro ha
      obtain ⟨e, rfl⟩ := piece_is_singleton hv hs ha
      exact mem_singletons.mpr ⟨e, Six.mem_edges.mpr ⟨{e}, ha, Finset.mem_singleton_self e⟩, rfl⟩

/-- Replacing each chosen edge by a singleton piece preserves every packing weight. -/
theorem count_eq (n : ℕ) : CapOneStatement.count n = P n := by
  rw [CapOneStatement.count, P, Six.poly]
  refine Finset.sum_bij (fun m _ => singletons m)
    (fun _ h => singleton_packing h) ?_ ?_ ?_
  · intro a _ b _ hab
    simpa only [edges_singletons] using congrArg Six.edges hab
  · intro p hp
    obtain ⟨hm, he⟩ := packing_to_matching hp
    exact ⟨Six.edges p, hm, he⟩
  · intro m _
    simp [singletons]

end OneLadder

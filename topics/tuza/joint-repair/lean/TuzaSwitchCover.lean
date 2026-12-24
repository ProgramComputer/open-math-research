import TuzaOccupancyBridge

/-!
The residual switch cover for a fixed score-maximizing packing and
any disjoint family of reference blocks. Private links need no base
purchase. The page selection may therefore use all their free pages.
-/
noncomputable section
namespace TuzaUniform.Bridge
open Tuza TuzaUniform.Switch
open scoped Classical BigOperators

variable {V I : Type*} {G : SimpleGraph V} {O A B P : Finset (Finset V)}

private theorem block_side {m : Marked.Mark V} (hm : Marked.Private G O (A ∪ P) m)
    {e : Sym2 V} (he : e ∈ m.body G) (blue : e ∈ edges G O) (free : e ∉ edges G (A ∪ P)) :
    e ∈ m.sides := by
  revert he blue free
  refine Sym2.inductionOn e fun u v he blue free => ?_
  obtain ⟨ha,hu,hv⟩ := mem_pair_edges.mp he
  have hn := ha.ne
  have hz : s(u,v) ≠ s(m.z,m.x) := fun h => hm.redHinge (show s(m.z,m.x) ∈ edges G O from h ▸ blue)
  have hmiss : ¬ (u ∈ m.owner ∧ v ∈ m.owner) :=
    fun h => free (mem_edges.mpr ⟨_,hm.source,mem_pair_edges.mpr ⟨ha,h⟩⟩)
  simp only [Marked.Mark.vertices, hm.isTet, ite_true, Marked.Mark.page,
    Marked.Mark.owner, Marked.Mark.sides, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Sym2.eq_iff] at hu hv hmiss hz ⊢
  grind

variable [Fintype I] {F : TetraFamily G O A B I} {ref : I × Bool → Bool}
    {q W : Finset V}

def extra (F : TetraFamily G O A B I) (ref : I × Bool → Bool) : Finset (Sym2 V) :=
  Finset.univ.biUnion fun i => (F.mark ref i).sides

theorem extra_cost : (extra F ref).card ≤ 2 * Fintype.card I := by
  rw [Nat.mul_comm, ← Finset.card_univ]
  exact Finset.card_biUnion_le_card_mul _ _ 2 (fun _ _ => Finset.card_le_two)

theorem extra_graph {e : Sym2 V} (he : e ∈ extra F ref) : e ∈ G.edgeSet := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  exact edges_graph ((F.isPrivate ref i).blue hi)

private theorem private_page {m : Marked.Mark V} (ho : Optimal G O A P)
    (hm : Marked.Private G O (A ∪ P) m) (hb : TwoBlue G O m.owner)
    (hw : FreePage G O A P m.owner W) : W = m.page := by
  have hs := hm.single ho hb
  exact (chosenPage_unique hs hw).symm.trans (chosenPage_unique hs (hm.free_page ho hb))

private theorem retained (ho : Optimal G O A P) (eq : F.outcome ref = A ∪ P)
    (hq : q ∈ P.filter (TwoBlue G O)) (hw : FreePage G O A P q W)
    (miss : Disjoint (triangleEdges G W) (extra F ref)) : q ∈ B := by
  have hk : q ∈ F.outcome ref := by
    rw [eq]
    exact Finset.mem_union_right _ (Finset.mem_filter.mp hq).1
  rcases Finset.mem_union.mp hk with hb | hc
  · exact hb
  obtain ⟨i, hi⟩ := F.mem_chosen.mp hc
  have hm := F.isPrivate ref i
  rw [eq] at hm
  have he : (F.mark ref i).owner = q := (F.mark_owner ref i).trans hi
  have hb : TwoBlue G O (F.mark ref i).owner := he.symm ▸ (Finset.mem_filter.mp hq).2
  have hp := private_page ho hm hb (he.symm ▸ hw)
  rw [hp] at miss
  let e := s((F.mark ref i).a,(F.mark ref i).x)
  have hs : e ∈ (F.mark ref i).sides := by simp [e,Marked.Mark.sides]
  have hf : e ∈ bluePart G O (F.mark ref i).page := hm.side_eq.symm ▸ hs
  exact False.elim (Finset.disjoint_left.mp miss (Finset.mem_inter.mp hf).1
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hs⟩))

private theorem avoids (eq : F.outcome ref = A ∪ P)
    (hb : q ∈ B) (hw : FreePage G O A P q W)
    (miss : Disjoint (triangleEdges G W) (extra F ref)) (i : I) :
    Disjoint (F.block i).domain (triangleEdges G W) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  by_cases blue : e ∈ edges G O
  · have free : e ∉ edges G (A ∪ P) := by
      rw [edges_union]
      intro hk
      rcases Finset.mem_union.mp hk with ha | hp
      · exact Finset.disjoint_left.mp hw.2.1 ha hf
      · exact Finset.disjoint_left.mp hw.2.2.2.2 (Finset.mem_inter.mpr ⟨hf, blue⟩) hp
    have hm := F.isPrivate ref i
    rw [eq] at hm
    rw [← F.mark_body ref i] at he
    exact Finset.disjoint_left.mp miss hf
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, block_side hm he blue free⟩)
  · have hr : e ∈ redPart G O W := Finset.mem_sdiff.mpr ⟨hf, blue⟩
    rw [hw.2.2.2.1] at hr
    exact Finset.disjoint_left.mp (F.avoid i) he
      (mem_edges.mpr ⟨_, hb, (Finset.mem_sdiff.mp hr).1⟩)

/-- Coordinate every missed free page. For a private link choose the
mark's coordinates, so its red hinge is the required witness. -/
theorem candidate (ho : Optimal G O A P) (eq : F.outcome ref = A ∪ P)
    (hq : q ∈ P.filter (TwoBlue G O))
    (keep : q ∉ Boundary.links G O A P \ privateLinks G O A (A ∪ P))
    (hw : FreePage G O A P q W) (miss : Disjoint (triangleEdges G W) (extra F ref)) :
    ∃ p : Page F P, p.new = W := by
  have hb := retained ho eq hq hw miss
  have hd := avoids eq hb hw miss
  by_cases hl : q ∈ Boundary.links G O A P
  · have hm : q ∈ privateLinks G O A (A ∪ P) :=
      Classical.byContradiction fun hn => keep (Finset.mem_sdiff.mpr ⟨hl, hn⟩)
    rw [Boundary.privateLinks_eq ho] at hm
    obtain ⟨_,m,hpriv,rfl⟩ := Finset.mem_filter.mp hm
    have hp := private_page ho hpriv (Finset.mem_filter.mp hq).2 hw
    subst W
    exact ⟨⟨m.a,m.b,m.z,m.x,hq,hb,hpriv.redBase,hw,hd,fun _ => hpriv.redHinge⟩, rfl⟩
  · obtain ⟨hqP,hqB⟩ := Finset.mem_filter.mp hq
    obtain ⟨a,b,hred⟩ := Sym2.exists.mp
      (Finset.card_eq_one.mp (redPart_single (ho.pack.1 q hqP) hqB))
    have hs : s(a,b) ∈ redPart G O q := by rw [hred]; simp
    have ht : s(a,b) ∈ redPart G O W := by rw [hw.2.2.2.1]; exact hs
    obtain ⟨z,_,_,rfl⟩ := apex_of_edge (ho.pack.1 q hqP) (Finset.mem_sdiff.mp hs).1
    obtain ⟨x,_,_,rfl⟩ := apex_of_edge hw.1 (Finset.mem_sdiff.mp ht).1
    exact ⟨⟨a,b,z,x,hq,hb,(Finset.mem_sdiff.mp hs).2,hw,hd,
      fun h => False.elim (hl h)⟩,rfl⟩

/-- All free pages except those of nonprivate links admit a cover of size
at most 2J + 4C. The source count, hinge count and face score must come
from this same score-maximizing configuration. -/
theorem switch_cover [Fintype V] (h : ScoreOptimal G O A P)
    (F : TetraFamily G O A B I) (eq : F.outcome ref = A ∪ P) :
    ∃ L : Finset (Sym2 V), (∀ e ∈ L, e ∈ G.edgeSet) ∧
      L.card ≤ 2 * Fintype.card I + 2 * (faceScore G O A (A ∪ P) - 4 * Fintype.card I) ∧
      ∀ q ∈ P.filter (TwoBlue G O),
        q ∉ Boundary.links G O A P \ privateLinks G O A (A ∪ P) →
        ∀ W, FreePage G O A P q W → ¬ Disjoint (triangleEdges G W) L := by
  obtain ⟨L, hl, hits⟩ := (Page.system h.toOptimal eq).patch_bound (Page.faceInputs h eq)
  let patch := L.toFinset.filter (· ∈ G.edgeSet)
  refine ⟨extra F ref ∪ patch, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h₁ | h₂
    · exact extra_graph h₁
    exact (Finset.mem_filter.mp h₂).2
  · have hd : patch.card ≤ L.length := by
      apply (Finset.card_filter_le _ _).trans
      rw [List.card_toFinset]
      exact List.Sublist.length_le (List.dedup_sublist _)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add extra_cost (hd.trans hl))
  · intro q hq keep W hw miss
    have miss' := miss.mono_right (Finset.subset_union_left (s₂ := patch))
    obtain ⟨p, rfl⟩ := candidate h.toOptimal eq hq keep hw miss'
    obtain ⟨e,he,hp⟩ := hits p
    have ht := (p.mem_new e).mp hp
    have hg := (mem_triangleEdges.mp ht).1
    exact Finset.disjoint_left.mp miss ht (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,hg⟩))

end TuzaUniform.Bridge

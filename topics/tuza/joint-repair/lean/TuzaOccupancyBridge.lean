import TuzaPackingBridge

/-! Derive the occupancy hypotheses for every actual disjoint page family. -/
noncomputable section
namespace TuzaUniform.Bridge.Page
open Tuza TuzaUniform.Switch
open scoped Classical BigOperators

variable {V I : Type*} {G : SimpleGraph V} {O A B P : Finset (Finset V)}
    {F : TetraFamily G O A B I} {ps : List (Page F P)}

private theorem incidence {T : Finset V} (r : ↥O)
    (ht : G.IsNClique 3 T) {e : Sym2 V}
    (he : e ∈ triangleEdges G T) (red : e ∉ edges G O)
    {b : Bool} (h : b = true ↔ Meet G r.val T) :
    (triangleEdges G T ∩ triangleEdges G r.val).card = b.toNat := by
  cases b with
  | false =>
    have hd : Disjoint (triangleEdges G r.val) (triangleEdges G T) :=
      Classical.byContradiction fun hn => Bool.false_ne_true (h.mpr hn)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hd.symm]
    simp
  | true =>
    obtain ⟨f,hf,hf'⟩ := meet_iff.mp (h.mp rfl)
    apply Finset.card_eq_one.mpr
    refine ⟨f, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨hf',hf⟩, ?_⟩⟩
    intro g hg
    obtain ⟨hg', hg⟩ := Finset.mem_inter.mp hg
    by_contra hn
    have sub := subset_of_two_edges ht hn hg' hf' hg hf
    exact red (mem_edges.mpr ⟨_,r.property, Marked.edges_sub sub he⟩)

theorem old_incidence (p : Page F P) (r : ↥O) :
    (triangleEdges G p.old ∩ triangleEdges G r.val).card =
      ((geometry F P).removes r p).toNat :=
  incidence r p.clique p.base_old p.red (p.removes_iff r)

theorem new_incidence (p : Page F P) (r : ↥O) :
    (triangleEdges G p.new ∩ triangleEdges G r.val).card =
      ((geometry F P).adds r p).toNat :=
  incidence r p.free.1 (mem_pair_edges.mpr ⟨p.new_adj.1,by simp,by simp⟩) p.red (p.adds_iff r)

theorem insert_disjoint (ps : List (Page F P)) : Disjoint (B \ removed ps) (inserted ps) := by
  apply Finset.disjoint_left.mpr
  intro t ht hs
  obtain ⟨p, hp, rfl⟩ := mem_inserted.mp hs
  obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp ht
  have hne : p.new ≠ p.old := p.free.ne_source p.memP
  exact Finset.disjoint_left.mp (F.retained.edges_disjoint hb p.retained hne)
    (mem_pair_edges.mpr ⟨p.new_adj.1, by simp [new], by simp [new]⟩) p.base_old

def count (ps : List (Page F P)) (r : ↥O) : ℕ :=
  (triangleEdges G r.val ∩ edges G (replace ps B)).card

theorem count_nil (F : TetraFamily G O A B I) (P : Finset (Finset V)) (r : ↥O) :
    count ([] : List (Page F P)) r = (triangleEdges G r.val ∩ edges G B).card := by
  simp [count, replace, removed, inserted]

theorem balance (hp : (geometry F P).Packed ps) (hr : Packing G (replace ps B)) (r : ↥O) :
    count ps r + total ps (fun p => ((geometry F P).removes r p).toNat) =
    count ([] : List (Page F P)) r + total ps (fun p => ((geometry F P).adds r p).toNat) := by
  let f := fun q => (triangleEdges G q ∩ triangleEdges G r.val).card
  have loss : total ps (fun p => ((geometry F P).removes r p).toNat) =
      ∑ q ∈ removed ps, f q := by
    rw [removed, List.sum_toFinset f (old_nodup hp)]
    simp only [total, List.map_map, Function.comp_def, f, old_incidence]
  have gain : total ps (fun p => ((geometry F P).adds r p).toNat) =
      ∑ q ∈ inserted ps, f q := by
    rw [inserted, List.sum_toFinset f (new_nodup hp)]
    simp only [total, List.map_map, Function.comp_def, f, new_incidence]
  have part : (∑ q ∈ B \ removed ps, f q) + (∑ q ∈ removed ps, f q) = ∑ q ∈ B, f q :=
    Finset.sum_sdiff removed_sub
  rw [loss, gain, count_nil, count, Finset.inter_comm, hr.edgeIntersectionCard,
    Finset.inter_comm (triangleEdges G r.val) (edges G B), F.retained.edgeIntersectionCard]
  change (∑ q ∈ replace ps B, f q) + _ = (∑ q ∈ B, f q) + _
  rw [replace, Finset.sum_union (insert_disjoint ps)]
  omega

theorem gates_at (F : TetraFamily G O A B I) (P : Finset (Finset V)) (r : ↥O) :
    ∃ L : List (Sym2 V), L.length ≤ count ([] : List (Page F P)) r ∧
      ∀ p, (geometry F P).removes r p = true → meet L ((geometry F P).gates p) := by
  refine ⟨(triangleEdges G r.val ∩ edges G B).toList, by rw [count_nil, Finset.length_toList], ?_⟩
  intro p h
  obtain ⟨e, he, hf⟩ := meet_iff.mp ((p.removes_iff r).mp h)
  have hg := mem_edges.mpr ⟨_, p.retained, hf⟩
  refine ⟨e, Finset.mem_toList.mpr (Finset.mem_inter.mpr ⟨he,hg⟩), ?_⟩
  obtain ⟨hab,haz,hbz⟩ := p.old_adj
  rw [old, edges_of_three hab haz hbz, Finset.mem_insert] at hf
  have hn : e ≠ s(p.a,p.b) := fun eq => p.red (mem_edges.mpr ⟨_,r.property,eq ▸ he⟩)
  change e ∈ [s(p.a,p.z),s(p.b,p.z)]
  simpa using hf.resolve_left hn

section
variable [Fintype I] {ref : I × Bool → Bool}

/-- At a saturated root the occupied outside edges and all variable
incidences exhaust its three edges. No free side can add to that root. -/
theorem no_new_side (eq : F.outcome ref = A ∪ P) (r : ↥O)
    (hs : count ([] : List (Page F P)) r + (F.ports r).card = 3) (p : Page F P) :
    (geometry F P).adds r p = false := by
  let S := (F.ports r).image (F.incidence r)
  have hd : Disjoint (triangleEdges G r.val ∩ edges G B) S := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.disjoint_left.mp (F.avoid _) (F.inc_mem _ _) (Finset.mem_inter.mp he).2
  have sub : (triangleEdges G r.val ∩ edges G B) ∪ S ⊆ triangleEdges G r.val := by
    refine Finset.union_subset Finset.inter_subset_left ?_
    intro e he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    exact F.inc_root hq
  have cover := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (F.inc_inj r)]
    rw [count_nil] at hs
    exact (triangleEdges_card_le_three (F.outer.roots.1 _ r.property)).trans hs.ge)
  apply Bool.eq_false_iff.mpr
  intro ha
  obtain ⟨e, he, hf⟩ := meet_iff.mp ((p.adds_iff r).mp ha)
  have blue := mem_edges.mpr ⟨_,r.property,he⟩
  rw [← cover] at he
  rcases Finset.mem_union.mp he with he | he
  · have hb : B ⊆ A ∪ P := by rw [← eq]; exact Finset.subset_union_left
    have hk := edges_mono hb (Finset.mem_inter.mp he).2
    rw [edges_union] at hk
    rcases Finset.mem_union.mp hk with h | h
    · exact Finset.disjoint_left.mp p.free.2.1 h hf
    · exact Finset.disjoint_left.mp p.free.2.2.2.2 (Finset.mem_inter.mpr ⟨hf,blue⟩) h
  · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.disjoint_left.mp (p.avoid _) (F.inc_mem _ _) hf

variable [Fintype V]

def system (ho : Optimal G O A P) (eq : F.outcome ref = A ∪ P) :
    Candidates (geometry F P) where
  pages := enumeration _
  allPages p := Finset.mem_toList.mpr (Finset.mem_univ _)
  roots := enumeration _
  distinct := Finset.nodup_toList _
  allRoots r := Finset.mem_toList.mpr (Finset.mem_univ _)
  ports r := (F.ports r).card
  paired r := decide (r.val ∈ touched G O A)
  fixed := count
  eligible := eligible ho
  gatesAt := gates_at F P
  sameGate := same_gate
  noNewSide := no_new_side eq
  balance _ h := balance h (swapped ho eq h).retained
  positive _ h r := by
    let U := swapped ho eq h
    have hu := U.from_optimal (optimal_after ho h) (swapped_outcome ho eq h)
    exact Finset.card_pos.mpr (U.root_fixed hu r.property)
  room _ h r := (swapped ho eq h).port_room r

theorem faceInputs (h : ScoreOptimal G O A P) (eq : F.outcome ref = A ∪ P) :
    (system h.toOptimal eq).FaceInputs (faceScore G O A (A ∪ P)) (Fintype.card I) where
  count := port_count F (F.from_optimal h.toOptimal eq)
  coupled _ hp := faces h eq hp

end
end TuzaUniform.Bridge.Page

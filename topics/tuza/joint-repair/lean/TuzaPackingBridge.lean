import TuzaPageBridge

/-! Carry arbitrary page replacements through the fixed tetrahedra. -/
noncomputable section
namespace TuzaUniform.Bridge.Page
open Tuza TuzaUniform.Switch
open scoped Classical BigOperators

variable {V I : Type*} {G : SimpleGraph V} {O A B P : Finset (Finset V)}
    {F : TetraFamily G O A B I} {ps : List (Page F P)}

def removed (ps : List (Page F P)) := (ps.map old).toFinset
def inserted (ps : List (Page F P)) := (ps.map new).toFinset
def replace (ps : List (Page F P)) (K : Finset (Finset V)) := (K \ removed ps) ∪ inserted ps

theorem mem_removed {T : Finset V} : T ∈ removed ps ↔ ∃ p ∈ ps, p.old = T := by
  simp [removed]

theorem mem_inserted {T : Finset V} : T ∈ inserted ps ↔ ∃ p ∈ ps, p.new = T := by
  simp [inserted]

theorem removed_sub : removed ps ⊆ B := by
  intro q hq
  obtain ⟨p, _, rfl⟩ := mem_removed.mp hq
  exact p.retained

theorem removed_sub_sources : removed ps ⊆ P.filter (TwoBlue G O) := by
  intro q hq
  obtain ⟨p, _, rfl⟩ := mem_removed.mp hq
  exact p.source

theorem disjoint_pages (h : (geometry F P).Packed ps) {p q : Page F P}
    (hp : p ∈ ps) (hq : q ∈ ps) (hn : p ≠ q) :
    Disjoint (triangleEdges G p.new) (triangleEdges G q.new) := by
  let rel := fun a b => ¬meet ((geometry F P).edges a) ((geometry F P).edges b)
  let : Std.Symm rel := ⟨fun _ _ h' h'' => h' (meet_symm h'')⟩
  have hrel : ps.Pairwise rel := h
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact hrel.forall hp hq hn ⟨e, (p.mem_new e).mpr he, (q.mem_new e).mpr hf⟩

theorem old_unique (h : (geometry F P).Packed ps) {p q : Page F P}
    (hp : p ∈ ps) (hq : q ∈ ps) (he : p.old = q.old) : p = q := by
  by_contra hn
  have hb := same_base he
  exact Finset.disjoint_left.mp (disjoint_pages h hp hq hn)
    ((p.mem_new _).mp (List.mem_cons.mpr (.inl rfl)))
    ((q.mem_new _).mp (List.mem_cons.mpr (.inl hb)))

theorem old_nodup (h : (geometry F P).Packed ps) : (ps.map old).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ ((geometry F P).packed_nodup h)
  intro p q hp hq hn he
  exact hn (old_unique h hp hq he)

theorem new_nodup (h : (geometry F P).Packed ps) : (ps.map new).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ ((geometry F P).packed_nodup h)
  intro p q hp hq hn he
  obtain ⟨e,he'⟩ := triangleEdges_nonempty p.free.1
  exact Finset.disjoint_left.mp (disjoint_pages h hp hq hn) he' (he ▸ he')

/-- The pairwise hypothesis makes the assignment from a source to its
page a function on the removed sources. -/
theorem optimal_after (h : Optimal G O A P) (hp : (geometry F P).Packed ps) :
    Optimal G O A (replace ps P) := by
  let pick := fun q : Finset V =>
    if hq : ∃ p ∈ ps, p.old = q then (Classical.choose hq).new else q
  have hpick (p : Page F P) (hm : p ∈ ps) : pick p.old = p.new := by
    have hq : ∃ a ∈ ps, a.old = p.old := ⟨p, hm, rfl⟩
    unfold pick
    rw [dite_eq_left hq]
    obtain ⟨hc, he⟩ := Classical.choose_spec hq
    exact congrArg new (old_unique hp hc hm he)
  have hi : inserted ps = (removed ps).image pick := by
    ext q
    constructor
    · intro hq
      obtain ⟨p, hm, rfl⟩ := mem_inserted.mp hq
      exact Finset.mem_image.mpr ⟨p.old, mem_removed.mpr ⟨p, hm, rfl⟩, hpick p hm⟩
    · intro hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨p, hm, rfl⟩ := mem_removed.mp ht
      exact mem_inserted.mpr ⟨p, hm, (hpick p hm).symm⟩
  rw [replace, hi]
  apply h.replace_pages removed_sub_sources pick
  · intro q hq
    obtain ⟨p, hm, rfl⟩ := mem_removed.mp hq
    rw [hpick p hm]
    exact p.free
  · intro q hq r hr hn
    obtain ⟨p, hm, rfl⟩ := mem_removed.mp hq
    obtain ⟨u, hu, rfl⟩ := mem_removed.mp hr
    rw [hpick p hm, hpick u hu]
    exact disjoint_pages hp hm hu (fun he => hn (congrArg old he))

theorem avoids_block (ps : List (Page F P)) (i : I) :
    Disjoint (F.block i).domain (edges G (replace ps B)) := by
  rw [replace, edges_union, Finset.disjoint_union_right]
  refine ⟨(F.avoid i).mono_right (edges_mono Finset.sdiff_subset), ?_⟩
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨q,hq,he'⟩ := mem_edges.mp hf
  obtain ⟨p,_,rfl⟩ := mem_inserted.mp hq
  exact Finset.disjoint_left.mp (p.avoid i) he he'

section Block
variable [Fintype I] {ref : I × Bool → Bool}

theorem covered_by (eq : F.outcome ref = A ∪ P) (ps : List (Page F P)) :
    replace ps B ∪ F.chosen ref = A ∪ replace ps P := by
  have hd := F.retained.disjoint_of_edges (F.chosen_avoids ref)
  have hm : Disjoint (removed ps) (F.chosen ref) := hd.mono_left removed_sub
  have ha : Disjoint A (removed ps) := by
    apply Finset.disjoint_left.mpr
    intro q hq hr
    obtain ⟨_, hb⟩ := Finset.mem_filter.mp (removed_sub_sources hr)
    have h1 := F.outer.blue q hq
    unfold OneBlue at h1
    unfold TwoBlue at hb
    omega
  change B ∪ F.chosen ref = A ∪ P at eq
  ext q
  have hq := Finset.ext_iff.mp eq q
  have h1 := fun (x : q ∈ removed ps) (y : q ∈ F.chosen ref) => Finset.disjoint_left.mp hm x y
  have h2 := fun (x : q ∈ A) (y : q ∈ removed ps) => Finset.disjoint_left.mp ha x y
  simp only [replace, Finset.mem_union, Finset.mem_sdiff] at hq ⊢
  tauto

def swapped (ho : Optimal G O A P) (eq : F.outcome ref = A ∪ P)
    (h : (geometry F P).Packed ps) : TetraFamily G O A (replace ps B) I where
  outer := F.outer
  retained := (optimal_after ho h).combined.of_subset
    (by rw [← covered_by eq ps]; exact Finset.subset_union_left)
  pages := by
    intro q hq
    apply Finset.mem_union_left
    refine Finset.mem_sdiff.mpr ⟨F.pages hq, ?_⟩
    intro hr
    obtain ⟨_, hb⟩ := Finset.mem_filter.mp (removed_sub_sources hr)
    have h1 := F.outer.blue q hq
    unfold OneBlue at h1
    unfold TwoBlue at hb
    omega
  block := F.block
  separate := F.separate
  avoid := avoids_block ps

theorem swapped_outcome (ho : Optimal G O A P) (eq : F.outcome ref = A ∪ P)
    (h : (geometry F P).Packed ps) :
    (swapped ho eq h).outcome ref = A ∪ replace ps P := covered_by eq ps

theorem faces (best : ScoreOptimal G O A P) (eq : F.outcome ref = A ∪ P)
    (h : (geometry F P).Packed ps) :
    Nonempty (Complementary (enumeration ↥O)
      (fun r : ↥O => decide (r.val ∈ touched G O A))
      (fun r => (F.ports r).card)
      (fun r => (triangleEdges G r.val ∩ edges G (replace ps B)).card)
      (faceScore G O A (A ∪ P))) :=
  block_faces (swapped best.toOptimal eq h) best (optimal_after best.toOptimal h)
    (swapped_outcome best.toOptimal eq h)

end Block
end TuzaUniform.Bridge.Page

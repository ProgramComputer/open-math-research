import PageCover
import TuzaPortBridge
import TuzaLean.PrivatePage
import TuzaLean.LinkStats

/-! Interpret the switch geometry using actual triangles, sides and roots. -/
noncomputable section
namespace TuzaUniform.Bridge
open Tuza TuzaUniform.Switch
open scoped Classical BigOperators

variable {V I : Type*} {G : SimpleGraph V} {O A B P : Finset (Finset V)}

/-- An oriented free page whose source is retained outside the fixed
blocks. Links are allowed if their hinge is red. The two orientations
of a base cause no double counting since they give meeting pages. -/
structure Page (F : TetraFamily G O A B I) (P : Finset (Finset V)) where
  a : V
  b : V
  z : V
  x : V
  source : ({a,b,z} : Finset V) ∈ P.filter (TwoBlue G O)
  retained : ({a,b,z} : Finset V) ∈ B
  red : s(a,b) ∉ edges G O
  free : FreePage G O A P {a,b,z} {a,b,x}
  avoid : ∀ i, Disjoint (F.block i).domain (triangleEdges G {a,b,x})
  link : ({a,b,z} : Finset V) ∈ Boundary.links G O A P → s(z,x) ∉ edges G O

namespace Page
variable {F : TetraFamily G O A B I}

instance [Fintype V] : Fintype (Page F P) :=
  Fintype.ofInjective (fun p : Page F P => (p.a,p.b,p.z,p.x)) (by
    rintro ⟨a,b,z,x,_⟩ ⟨c,d,w,y,_⟩ he
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl,rfl⟩
    rfl)

def old (p : Page F P) : Finset V := {p.a,p.b,p.z}
def new (p : Page F P) : Finset V := {p.a,p.b,p.x}

theorem memP (p : Page F P) : p.old ∈ P := (Finset.mem_filter.mp p.source).1

theorem clique (p : Page F P) : G.IsNClique 3 p.old := F.retained.1 _ p.retained

theorem old_adj (p : Page F P) : G.Adj p.a p.b ∧ G.Adj p.a p.z ∧ G.Adj p.b p.z :=
  SimpleGraph.is3Clique_triple_iff.mp p.clique

theorem new_adj (p : Page F P) : G.Adj p.a p.b ∧ G.Adj p.a p.x ∧ G.Adj p.b p.x :=
  SimpleGraph.is3Clique_triple_iff.mp p.free.1

theorem apex_ne (p : Page F P) : p.x ≠ p.z :=
  fun he => p.free.ne_source p.memP (by rw [he])

private theorem wings {a b c : V} (h : G.IsNClique 3 {a,b,c})
    (hb : TwoBlue G O {a,b,c}) (hr : s(a,b) ∉ edges G O) :
    s(a,c) ∈ edges G O ∧ s(b,c) ∈ edges G O := by
  obtain ⟨hab,hac,hbc⟩ := SimpleGraph.is3Clique_triple_iff.mp h
  have hsub : bluePart G O {a,b,c} ⊆ {s(a,c),s(b,c)} := by
    intro e he
    obtain ⟨he', heO⟩ := Finset.mem_inter.mp he
    rw [edges_of_three hab hac hbc, Finset.mem_insert] at he'
    exact he'.resolve_left (fun he => hr (he ▸ heO))
  have heq := Finset.eq_of_subset_of_card_le hsub
    (show ({s(a,c),s(b,c)} : Finset (Sym2 V)).card ≤ (bluePart G O {a,b,c}).card from
      Finset.card_le_two.trans hb.ge)
  exact ⟨(Finset.mem_inter.mp (show s(a,c) ∈ bluePart G O {a,b,c} by rw [heq]; simp)).2,
    (Finset.mem_inter.mp (show s(b,c) ∈ bluePart G O {a,b,c} by rw [heq]; simp)).2⟩

private theorem root_of_edge {a b : V} (h : s(a,b) ∈ edges G O) :
    ∃ r : ↥O, decide (a ∈ r.val) = true ∧ decide (b ∈ r.val) = true := by
  obtain ⟨r,hr,he⟩ := mem_edges.mp h
  obtain ⟨_,ha,hb⟩ := mem_pair_edges.mp he
  exact ⟨⟨r,hr⟩, decide_eq_true ha, decide_eq_true hb⟩

theorem blue_gates (p : Page F P) :
    s(p.a,p.z) ∈ edges G O ∧ s(p.b,p.z) ∈ edges G O :=
  wings p.clique (Finset.mem_filter.mp p.source).2 p.red

theorem blue_sides (p : Page F P) :
    s(p.a,p.x) ∈ edges G O ∧ s(p.b,p.x) ∈ edges G O :=
  wings p.free.1 p.free.2.2.1 p.red

def geometry (F : TetraFamily G O A B I) (P : Finset (Finset V)) :
    Geometry (Page F P) (↥O) V (Sym2 V) where
  edge u v := s(u,v)
  unordered := by
    intro a b c d h
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> grind
  onRoot r x := decide (x ∈ r.val)
  separate := by
    intro r s a b hn ha hb hc hd
    exact F.root_unique
      (clique_pair_mem (F.outer.roots.1 _ r.property) (of_decide_eq_true ha)
        (of_decide_eq_true hb) hn)
      (clique_pair_mem (F.outer.roots.1 _ s.property) (of_decide_eq_true hc)
        (of_decide_eq_true hd) hn)
  a := Page.a
  b := Page.b
  z := Page.z
  x := Page.x
  newApex := Page.apex_ne
  offLeft p := p.new_adj.2.1.ne.symm
  offRight p := p.new_adj.2.2.ne.symm
  red := by
    intro p r ha
    apply decide_eq_false
    intro hb
    exact p.red (mem_edges.mpr ⟨_,r.property,mem_pair_edges.mpr
      ⟨p.old_adj.1, of_decide_eq_true ha, hb⟩⟩)
  leftGate p := root_of_edge p.blue_gates.1
  rightGate p := root_of_edge p.blue_gates.2
  leftSide p := root_of_edge p.blue_sides.1
  rightSide p := root_of_edge p.blue_sides.2

theorem mem_new (p : Page F P) (e : Sym2 V) :
    e ∈ (geometry F P).edges p ↔ e ∈ triangleEdges G p.new := by
  obtain ⟨hab,hax,hbx⟩ := p.new_adj
  change e ∈ [s(p.a,p.b), s(p.a,p.x), s(p.b,p.x)] ↔ e ∈ triangleEdges G {p.a,p.b,p.x}
  simp [edges_of_three hab hax hbx]

theorem mem_gate (p : Page F P) {e : Sym2 V} (he : e ∈ (geometry F P).gates p) :
    e ∈ triangleEdges G p.old := by
  obtain ⟨hab,haz,hbz⟩ := p.old_adj
  change e ∈ [s(p.a,p.z),s(p.b,p.z)] at he
  simp [old, edges_of_three hab haz hbz] at *
  exact Or.inr he

theorem base_old (p : Page F P) : s(p.a,p.b) ∈ triangleEdges G p.old :=
  mem_pair_edges.mpr ⟨p.old_adj.1, by simp [old], by simp [old]⟩

theorem same_base {p q : Page F P} (he : p.old = q.old) :
    (geometry F P).base p = (geometry F P).base q := by
  have hs : (redPart G O p.old).card = 1 := redPart_single p.clique
    (Finset.mem_filter.mp p.source).2
  change s(p.a,p.b) = s(q.a,q.b)
  exact Finset.card_le_one.mp hs.le _ (Finset.mem_sdiff.mpr ⟨p.base_old,p.red⟩)
    _ (Finset.mem_sdiff.mpr ⟨he.symm ▸ q.base_old, q.red⟩)

theorem same_gate (p q : Page F P)
    (hm : meet ((geometry F P).gates p) ((geometry F P).gates q)) :
    (geometry F P).base p = (geometry F P).base q := by
  obtain ⟨e, hp, hq⟩ := hm
  apply same_base
  by_contra hn
  exact Finset.disjoint_left.mp (F.retained.edges_disjoint p.retained q.retained hn)
    (p.mem_gate hp) (q.mem_gate hq)

private theorem touch {a b c : V} {r : ↥O}
    (h : G.IsNClique 3 {a,b,c}) (hr : s(a,b) ∉ edges G O) :
    Meet G r.val {a,b,c} ↔ c ∈ r.val ∧ (a ∈ r.val ∨ b ∈ r.val) := by
  obtain ⟨hab,hac,hbc⟩ := SimpleGraph.is3Clique_triple_iff.mp h
  rw [meet_iff, edges_of_three hab hac hbc]
  constructor
  · rintro ⟨e, he, he'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl | rfl
    · exact False.elim (hr (mem_edges.mpr ⟨_,r.property,he⟩))
    · exact ⟨(mem_pair_edges.mp he).2.2, .inl (mem_pair_edges.mp he).2.1⟩
    · exact ⟨(mem_pair_edges.mp he).2.2, .inr (mem_pair_edges.mp he).2.1⟩
  · rintro ⟨hc, ha | hb⟩
    · exact ⟨_, mem_pair_edges.mpr ⟨hac,ha,hc⟩, by simp⟩
    · exact ⟨_, mem_pair_edges.mpr ⟨hbc,hb,hc⟩, by simp⟩

theorem removes_iff (p : Page F P) (r : ↥O) :
    (geometry F P).removes r p = true ↔ Meet G r.val p.old := by
  rw [old, touch (r := r) p.clique p.red]
  simp [geometry, Geometry.removes, Geometry.anchor]

theorem adds_iff (p : Page F P) (r : ↥O) :
    (geometry F P).adds r p = true ↔ Meet G r.val p.new := by
  rw [new, touch (r := r) p.free.1 p.red]
  simp [geometry, Geometry.adds, Geometry.anchor]

theorem eligible (h : Optimal G O A P) (p : Page F P) :
    Eligible (geometry F P) (fun r => decide (r.val ∈ touched G O A)) p := by
  by_cases hl : p.old ∈ Boundary.links G O A P
  · have hu := h.outer.unpaired_hall (Packing.single p.clique)
      (h.avoid.mono_right (edges_mono (Finset.singleton_subset_iff.mpr p.memP)))
    rw [Finset.card_singleton] at hu
    obtain ⟨r,hr⟩ := Finset.card_pos.mp hu
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨ho,hm⟩ := mem_touch_single.mp ht
    refine .inr ⟨⟨⟨r,ho⟩,(p.removes_iff _).mpr hm,decide_eq_false hn⟩, ?_⟩
    intro s hz
    apply decide_eq_false
    intro hx
    exact p.link hl (mem_edges.mpr ⟨_,s.property,clique_pair_mem
      (h.outer.roots.1 _ s.property) (of_decide_eq_true hz) hx p.apex_ne.symm⟩)
  · refine .inl ?_
    intro r hr
    apply decide_eq_false
    intro ht
    exact hl (mem_touched_iff.mpr ⟨p.source,_,ht,((p.removes_iff r).mp hr).symm⟩)

end Page
end TuzaUniform.Bridge

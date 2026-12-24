import MarkingDouble

/-!
# Counting the supported cover

Each owner pays for three edges if inactive, at most two if active,
and one if it has multiple pages. We add the two savings to the left
side of the bound. No uniqueness assumption on page choices is needed.
-/

noncomputable section
namespace TuzaMarking
open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V} {P : Finset (Finset V)}
  {A T : Finset V} {e : Sym2 V}

def bases (G : SimpleGraph V) (P : Finset (Finset V)) (T : Finset V) :=
  (sides T).filter (fun e => ∃ v z t x, Fan G P v z t x ∧ T = {v,z,t} ∧ e = s(z,t))

def marks (G : SimpleGraph V) (P : Finset (Finset V)) (T : Finset V) :=
  (sides T).filter (Marked G P T)

def selected (G : SimpleGraph V) (P : Finset (Finset V)) (T : Finset V) :=
  if Active G P T then bases G P T ∪ marks G P T else sides T

def cover (G : SimpleGraph V) (P : Finset (Finset V)) : Finset (Sym2 V) :=
  P.biUnion (selected G P)

theorem base_count (h : Setup G P) : (bases G P T).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨v,z,t,x,p,rfl,rfl⟩ := (Finset.mem_filter.mp he).2
  obtain ⟨w,a,b,y,q,eq,rfl⟩ := (Finset.mem_filter.mp hf).2
  exact (p.same q h eq).2

theorem mark_count (h : Setup G P) : (marks G P T).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  exact (Finset.mem_filter.mp he).2.unique (Finset.mem_filter.mp hf).2 h

theorem no_marks (h : Setup G P) (hr : Multiple G P T) : (marks G P T).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨v,z,t,x,w,b,m,rfl,_⟩ := (Finset.mem_filter.mp he).2
  exact m.single h hr

theorem selected_bound (h : Setup G P) (ht : T ∈ P) :
    (selected G P T).card + (if Active G P T then 1 else 0) +
      (if Multiple G P T then 1 else 0) ≤ 3 := by
  by_cases ha : Active G P T
  · rw [selected, ite_eq_left ha, ite_eq_left ha]
    have hu := Finset.card_union_le (bases G P T) (marks G P T)
    have hb := base_count (T := T) h
    by_cases hr : Multiple G P T
    · rw [ite_eq_left hr]
      have hm := no_marks h hr
      omega
    · rw [ite_eq_right hr]
      have hm := mark_count (T := T) h
      omega
  · have hr : ¬Multiple G P T := by
      rintro ⟨U,_,hu,_⟩
      exact ha ⟨U,hu⟩
    rw [selected, ite_eq_right ha, ite_eq_right ha, ite_eq_right hr, add_zero, add_zero]
    obtain ⟨a,b,c,_,_,_,rfl⟩ := SimpleGraph.is3Clique_iff.mp (h.pack.1 _ ht)
    rw [sides_three (h.pack.1 _ ht)]
    exact Finset.card_le_three

theorem cover_bound (h : Setup G P) :
    (cover G P).card + (P.filter (Active G P)).card +
      (P.filter (Multiple G P)).card ≤ 3 * P.card := by
  have total := Finset.sum_le_sum (s := P) fun _ ht => selected_bound h ht
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter] at total
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at total
  have cost : (cover G P).card ≤ ∑ T ∈ P, (selected G P T).card := Finset.card_biUnion_le
  rw [Nat.mul_comm]
  exact (Nat.add_le_add (Nat.add_le_add cost le_rfl) le_rfl).trans total

theorem supported : cover G P ⊆ support P := by
  intro e he
  obtain ⟨T,ht,he⟩ := Finset.mem_biUnion.mp he
  refine mem_support.mpr ⟨_,ht,?_⟩
  unfold selected at he
  split at he
  · rcases Finset.mem_union.mp he with he | he <;> exact (Finset.mem_filter.mp he).1
  · exact he

/-- Every missed triangle would be residual. Its required mark belongs
to the cover, a contradiction. -/
theorem hit (h : Setup G P) (ha : G.IsNClique 3 A) : ∃ e ∈ sides A, e ∈ cover G P := by
  by_contra miss
  have active (T) (ht : T ∈ P) (mt : Meet T A) : Active G P T := by
    by_contra hn
    obtain ⟨e,he,hf⟩ := mt
    exact miss ⟨_,hf,Finset.mem_biUnion.mpr ⟨T,ht,by rw [selected,ite_eq_right hn]; exact he⟩⟩
  have r : Residual G P A := by
    refine ⟨ha,active,?_⟩
    intro v z t x p he
    have act : Active G P {v,z,t} := ⟨_,p.page⟩
    apply miss
    refine ⟨_,he,Finset.mem_biUnion.mpr ⟨_,p.own,?_⟩⟩
    rw [selected,ite_eq_left act]
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨p.base,_,_,_,_,p,rfl,rfl⟩)
  obtain ⟨T,ht,e,he,hm,hf⟩ := r.mark h
  apply miss
  refine ⟨_,hf,Finset.mem_biUnion.mpr ⟨_,ht,?_⟩⟩
  rw [selected,ite_eq_left (active T ht ⟨e,he,hf⟩)]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,hm⟩)

/-- A supported cover for every given maximum packing. -/
theorem marking : Intended.{u} := by
  intro V _ G P free pack best
  have h : Setup G P := ⟨free,pack,best⟩
  refine ⟨cover G P,supported,fun _ he => h.edge (supported he),?_,cover_bound h⟩
  intro a b c ab ac bc
  have tri := SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩
  obtain ⟨e,he,hc⟩ := hit h tri
  rw [sides_three tri] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact .inl hc
  · exact .inr (.inl hc)
  · exact .inr (.inr hc)

/-- The bound in subtraction form, with both consequences at the
threshold k. The cover is the same in all three conclusions. -/
theorem supported_cover {V : Type u} [Finite V] (G : SimpleGraph V)
    (P : Finset (Finset V)) (free : G.CliqueFree 4) (pack : Packing G P)
    (best : ∀ Q, Packing G Q → Q.card ≤ P.card) :
    let k := P.card
    let a := (P.filter (Active G P)).card
    let r := (P.filter (Multiple G P)).card
    ∃ C : Finset (Sym2 V), C ⊆ support P ∧
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      (∀ v z w, G.Adj v z → G.Adj v w → G.Adj z w →
        s(v,z) ∈ C ∨ s(v,w) ∈ C ∨ s(z,w) ∈ C) ∧
      C.card ≤ 3 * k - a - r ∧
      (k ≤ a + r → C.card ≤ 2 * k) ∧ (k < a + r → C.card < 2 * k) := by
  obtain ⟨C,hs,he,hit,hc⟩ := marking G P free pack best
  dsimp only
  exact ⟨C,hs,he,hit,by omega,by omega,by omega⟩

end TuzaMarking

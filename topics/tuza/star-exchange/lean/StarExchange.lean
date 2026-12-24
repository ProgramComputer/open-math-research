import TuzaGraph

namespace Tuza
open Finset
variable {V : Type*} [DecidableEq V]

def row (a : V) (P : Family V) : Edges V := (used P).filter (a ∈ ·)

def distance (s t : Edges V) : ℕ := (s \ t).card + (t \ s).card

def rowDistance (u v : V) (P Q : Family V) : ℕ :=
  distance (row u P) (row u Q) + distance (row v P) (row v Q)

theorem incident_card {t : Edges V} (ht : Triangle t) (a : V) :
    (t.filter (a ∈ ·)).card % 2 = 0 := by
  obtain ⟨u, v, x, huv, hux, hvx, rfl⟩ := ht
  have h1 : ({u,v} : Finset V) ≠ {u,x} := by
    intro h
    have hmem : v ∈ ({u,x} : Finset V) := h ▸ (by simp : v ∈ ({u,v} : Finset V))
    simp [Ne.symm huv, hvx] at hmem
  have h2 : ({u,v} : Finset V) ≠ {v,x} := by
    intro h
    have hmem : u ∈ ({v,x} : Finset V) := h ▸ (by simp : u ∈ ({u,v} : Finset V))
    simp [huv, hux] at hmem
  have h3 : ({u,x} : Finset V) ≠ {v,x} := by
    intro h
    have hmem : u ∈ ({v,x} : Finset V) := h ▸ (by simp : u ∈ ({u,x} : Finset V))
    simp [huv, hux] at hmem
  by_cases au : a = u
  · subst a
    simp [tri, filter_insert, filter_singleton, huv, hux, h1]
  by_cases av : a = v
  · subst a
    simp [tri, filter_insert, filter_singleton, Ne.symm huv, hvx, h2]
  by_cases ax : a = x
  · subst a
    simp [tri, filter_insert, filter_singleton, Ne.symm hux, Ne.symm hvx, h3]
  simp [tri, filter_insert, filter_singleton, au, av, ax]

theorem row_even {G : Edges V} {P : Family V} (h : Packing G P) (a : V) :
    (row a P).card % 2 = 0 := by
  induction P using Finset.induction_on with
  | empty => simp [row, used]
  | @insert t P hn ih =>
    have hp : Packing G P :=
      ⟨fun s hs => h.1 s (mem_insert_of_mem hs),
       fun s hs r hr => h.2 s (mem_insert_of_mem hs) r (mem_insert_of_mem hr)⟩
    have ht := (h.1 t (mem_insert_self ..)).1
    have hd : Disjoint t (used P) := by
      rw [disjoint_left]
      intro e he heP
      obtain ⟨s, hs, hes⟩ := mem_biUnion.mp heP
      have hne : t ≠ s := by rintro rfl; exact hn hs
      exact disjoint_left.mp (h.2 t (mem_insert_self ..) s (mem_insert_of_mem hs) hne) he hes
    have dd : Disjoint (t.filter (a ∈ ·)) (row a P) :=
      hd.mono (filter_subset ..) (filter_subset ..)
    have eq : row a (insert t P) = t.filter (a ∈ ·) ∪ row a P := by
      simp [row, used, filter_union]
    rw [eq, card_union_of_disjoint dd]
    have := incident_card ht a
    have := ih hp
    omega

theorem rowDiff {G : Edges V} {P Q : Family V} (hp : Packing G P) (hq : Packing G Q)
    {a : V} {e : Finset V} (ha : a ∈ e) (he : e ∉ used P) (hf : e ∈ used Q) :
    2 ≤ distance (row a P) (row a Q) := by
  have pos : 0 < (row a Q \ row a P).card := by
    refine card_pos.mpr ⟨e, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hf,ha⟩,?_⟩⟩
    intro h
    exact he (mem_filter.mp h).1
  have h1 := card_sdiff_add_card_inter (row a P) (row a Q)
  have h2 := card_sdiff_add_card_inter (row a Q) (row a P)
  rw [inter_comm] at h2
  have := row_even hp a
  have := row_even hq a
  unfold distance
  omega

theorem omit_spoke {G : Edges V} (h : MinimalFailure G)
    {a b : Finset V} (ha : a ∈ G) (hb : b ∈ G) (hne : b ≠ a) :
    ∃ P, Opt (G.erase a) P ∧ b ∉ used P ∧ Opt G P := by
  obtain ⟨P, op, ok⟩ := avoidTwo h ha hb hne
  exact ⟨P, ⟨packing_up ok (erase_subset ..),
      fun _ hq => op.2 _ (packing_up hq (erase_subset ..))⟩,
    (subset_erase.mp (packed_subset ok)).2, op⟩

theorem hit_spoke {G : Edges V} {u v x : V} (huv : u ≠ v) (hux : u ≠ x)
    (hvx : v ≠ x) (inc : tri u v x ⊆ G)
    {R P : Family V} (maxG : Opt G R) (rh : Packing (G.erase {u,v}) R)
    (op : Opt (G.erase {u,v}) P) :
    {u,x} ∈ used P ∨ {v,x} ∈ used P := by
  by_contra! miss
  have he := (subset_erase.mp (packed_subset op.1)).2
  have free : Disjoint (tri u v x) (used P) := by
    rw [disjoint_left]
    intro e he'
    simp only [tri, mem_insert, mem_singleton] at he'
    rcases he' with rfl | rfl | rfl
    · exact he
    · exact miss.1
    · exact miss.2
  have hp := packing_up op.1 (erase_subset ..)
  obtain ⟨hp',card⟩ := putTriangle hp ⟨u,v,x,huv,hux,hvx,rfl⟩ inc free
  have := maxG.2 _ hp'
  have := op.2 _ rh
  omega

/-- In a minimal failure, deleting any edge of a triangle gives a family
of optimum packings in which both one-spoke patterns occur. From one such
pattern, dropping the used spoke changes at least four terminal incidences.
This rules out a one- or two-coordinate symmetric exchange. -/
theorem twoStarObstruction {G : Edges V} (bad : MinimalFailure G)
    {u v x : V} (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x)
    (inc : tri u v x ⊆ G) :
    let H := G.erase {u,v}
    (∃ P, Opt H P ∧ {u,x} ∈ used P ∧ {v,x} ∉ used P) ∧
    (∃ Q, Opt H Q ∧ {u,x} ∉ used Q ∧ {v,x} ∈ used Q) ∧
    (∀ P, Opt H P → {u,x} ∈ used P ∧ {v,x} ∉ used P →
      ∀ Q, Opt H Q → {u,x} ∉ used Q → 4 ≤ rowDistance u v P Q) := by
  dsimp only
  have base : ({u,v} : Finset V) ∈ G := inc (by simp [tri])
  have a : ({u,x} : Finset V) ∈ G := inc (by simp [tri])
  have b : ({v,x} : Finset V) ∈ G := inc (by simp [tri])
  have diff : x ∉ ({u,v} : Finset V) := by simp [Ne.symm hux, Ne.symm hvx]
  have na : ({u,x} : Finset V) ≠ {u,v} := by
    intro h
    exact diff (h ▸ (by simp : x ∈ ({u,x} : Finset V)))
  have nb : ({v,x} : Finset V) ≠ {u,v} := by
    intro h
    exact diff (h ▸ (by simp : x ∈ ({v,x} : Finset V)))
  obtain ⟨P, op, mp, og⟩ := omit_spoke bad base b nb
  obtain ⟨Q, oq, mq, _⟩ := omit_spoke bad base a na
  have hit := @hit_spoke V _ G u v x huv hux hvx inc P
  refine ⟨⟨P,op,(@hit P og op.1 op).resolve_right mp,mp⟩,
          ⟨Q,oq,mq,(@hit Q og op.1 oq).resolve_left mq⟩, ?_⟩
  intro S os hS T ot hT
  have hv := (@hit T og op.1 ot).resolve_left hT
  have d1 := rowDiff ot.1 os.1 (by simp : u ∈ ({u,x} : Finset V)) hT hS.1
  have d2 := rowDiff os.1 ot.1 (by simp : v ∈ ({v,x} : Finset V)) hS.2 hv
  unfold rowDistance
  unfold distance at d1 d2 ⊢
  omega

end Tuza

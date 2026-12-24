import MarkingRule

/-!
# Why an owner receives at most one mark

Two marks at v would give two witness triangles. Delete their common
owner, add both witnesses, and move each other touched owner to one page.
A reply is either the partner page or a page of an outgoing connector.
The latter omits v and x. This distinction controls all combinations
of red and blue connectors.
-/

noncomputable section
namespace TuzaMarking
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {P : Finset (Finset V)}
  {A B T U W : Finset V} {v z t x w a b y i j d c u : V}

namespace Witness

theorem connector (m : Witness G P v z t x w b) : G.Adj v w :=
  (SimpleGraph.is3Clique_triple_iff.mp m.resid.tri).2.1

theorem outside (m : Witness G P v z t x w b) (h : Setup G P) : b ≠ t := by
  intro e
  subst b
  have eq := h.pack.2 _ m.source.own _ m.partner.own _ m.source.base m.partner.base
  exact m.connector.ne (m.source.same m.partner h eq).1

theorem other (m : Witness G P v z t x w b) : w ≠ t := by
  intro e
  subst w
  exact m.resid.unpaid m.source (by rw [sides_three m.resid.tri]; simp)

/-- A connector page omits the common tip, since it contains w whereas
the common tip is a distinct vertex nonadjacent to w. -/
theorem omits_tip (m : Witness G P v z t x w b) (h : Setup G P)
    (g : Fan G P v w c y) : x ∉ ({y,w,c} : Finset V) := by
  intro hx
  have hn : x ≠ w := fun e => m.partner.tip_out (by rw [e]; simp)
  exact m.partner.opposite h (g.new.isClique hx (by simp) hn)

/-- One allowed replacement for an owner meeting the witness. -/
def Reply (_ : Witness G P v z t x w b) (T U : Finset V) : Prop :=
  (T = {w,z,b} ∧ U = {x,z,b}) ∨
    ∃ c y, Fan G P v w c y ∧ T = {v,w,c} ∧ U = {y,w,c}

theorem available (m : Witness G P v z t x w b) (h : Setup G P)
    (ht : T ∈ P) (hn : T ≠ {v,z,t}) (hm : Meet T {v,z,w}) :
    ∃ U, m.Reply T U := by
  obtain ⟨e,he,hf⟩ := hm
  rw [sides_three m.resid.tri] at hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · exact (hn (h.pack.2 _ ht _ m.source.own _ he m.source.leg)).elim
  · obtain ⟨c,y,g⟩ := m.out (mem_support.mpr ⟨_,ht,he⟩)
    exact ⟨_,.inr ⟨_,_,g,h.pack.2 _ ht _ g.own _ he g.leg,rfl⟩⟩
  · have hw : s(z,w) ∈ sides {w,z,b} := by rw [Sym2.eq_swap]; exact m.partner.leg
    exact ⟨_,.inl ⟨h.pack.2 _ ht _ m.partner.own _ he hw,rfl⟩⟩

theorem page (m : Witness G P v z t x w b) (r : m.Reply T U) :
    Page G P T U := by
  rcases r with ⟨rfl,rfl⟩ | ⟨_,_,g,rfl,rfl⟩
  · exact m.partner.page
  · exact g.page

/-- Both witness triangles contain v. The partner tip x and any connector
tip are nonadjacent to v. The remaining sides are paid bases. -/
theorem avoids (m : Witness G P v z t x w b) (h : Setup G P) (r : m.Reply T U)
    (ha : Residual G P A) (hv : v ∈ A) : ¬Meet U A := by
  rcases r with ⟨rfl,rfl⟩ | ⟨_,_,g,rfl,rfl⟩
  · exact ha.avoids m.partner (m.source.tip_misses h ha.tri hv)
  · exact ha.avoids g (g.tip_misses h ha.tri hv)

/-- A connector page cannot use either red side of a partner page.
A shared blue base would require that the owners agree. -/
theorem avoids_partner (m : Witness G P v z t x w b) (h : Setup G P)
    (g : Fan G P v w c y) (p : Fan G P u a d x)
    (hn : ({v,w,c} : Finset V) ≠ {u,a,d}) : ¬Meet {y,w,c} {x,a,d} := by
  rintro ⟨e,he,hf⟩
  rw [sides_three p.new] at hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · exact m.omits_tip h g (side.mp he).1
  · exact m.omits_tip h g (side.mp he).1
  · exact hn (g.page.avoids h g.own p.own ⟨_,he,p.base⟩)

/-- The only compatibility check left concerns partner pages. Distinct
connector owners have common apex v, which forbids a collision there. -/
theorem compatible (m : Witness G P v z t x w b) (n : Witness G P v a i x u d)
    (h : Setup G P) (r : m.Reply T U) (s : n.Reply B W) (hn : T ≠ B)
    (partners : ({w,z,b} : Finset V) ≠ {u,a,d} → ¬Meet {x,z,b} {x,a,d}) :
    ¬Meet U W := by
  rcases r with ⟨rfl,rfl⟩ | ⟨c,y,g,rfl,rfl⟩ <;>
    rcases s with ⟨rfl,rfl⟩ | ⟨c',y',g',rfl,rfl⟩
  · exact partners hn
  · exact fun hm => n.avoids_partner h g' m.partner hn.symm hm.symm
  · exact m.avoids_partner h g n.partner hn
  · intro hm
    exact (g.collision g' h hn (i := v) (by simp) (by simp) hm).2.1 rfl

/-- The two witnesses meet only at v. A common partner apex would
complete a four-clique with the source. -/
theorem separate (m : Witness G P v z t x w b) (n : Witness G P v t z x u d)
    (h : Setup G P) : ¬Meet {v,z,w} {v,t,u} := by
  have wu : w ≠ u := by
    rintro rfl
    apply h.free {w,v,z,t}
    apply m.source.old.insert
    simp [m.connector.symm,m.partner.adj.1,n.partner.adj.1]
  have := m.other
  have := n.other
  have := m.source.adj.2.2.ne
  intro hm
  obtain ⟨i,j,hi,hj,hi',hj',hn⟩ := hm.vertices
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj hi' hj'
  grind

/-- The partner pages meet only at x. A common second endpoint of their
bases would complete a four-clique with x,z,t. -/
theorem partners (m : Witness G P v z t x w b) (n : Witness G P v t z x u d)
    (h : Setup G P) : ¬Meet {x,z,b} {x,t,d} := by
  have bd : b ≠ d := by
    rintro rfl
    apply h.free {b,x,z,t}
    apply m.source.new.insert
    simp [m.partner.tip.2.1.symm,m.partner.tip.2.2.symm,n.partner.tip.2.2.symm]
  have := m.outside h
  have := n.outside h
  have := m.source.adj.2.2.ne
  intro hm
  obtain ⟨i,j,hi,hj,hi',hj',hn⟩ := hm.vertices
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj hi' hj'
  grind

/-- Delete one owner without replacing it. All others touched by the two
witnesses can be replaced simultaneously, for a gain of one triangle. -/
theorem impossible (m : Witness G P v z t x w b) (n : Witness G P v t z x u d)
    (h : Setup G P) : False := by
  let Q : Finset (Finset V) := {{v,z,w},{v,t,u}}
  let R : Finset (Finset V) := {{v,z,t}}
  let S := fun T U => m.Reply T U ∨ n.Reply T U
  obtain ⟨pack,size⟩ := pack_pair m.resid.tri n.resid.tri (m.separate n h)
  have available (T) (ht : T ∈ P) (hr : T ∉ R) (hm : ∃ A ∈ Q, Meet T A) :
      ∃ U, S T U := by
    obtain ⟨A,ha,hm⟩ := hm
    simp only [R,Finset.mem_singleton] at hr
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · obtain ⟨U,hu⟩ := m.available h ht hr hm
      exact ⟨_,.inl hu⟩
    · rw [Finset.pair_comm z t] at hr
      obtain ⟨U,hu⟩ := n.available h ht hr hm
      exact ⟨_,.inr hu⟩
  have page (T U) (hs : S T U) : Page G P T U :=
    hs.elim m.page n.page
  have avoids (T U) (hs : S T U) (A) (ha : A ∈ Q) : ¬Meet U A := by
    have ar : Residual G P A ∧ v ∈ A := by
      simp only [Q,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨m.resid,by simp⟩
      · exact ⟨n.resid,by simp⟩
    exact hs.elim (fun r => m.avoids h r ar.1 ar.2) (fun r => n.avoids h r ar.1 ar.2)
  have compatible (T U B W) (hs : S T U) (hs' : S B W) (hn : T ≠ B) : ¬Meet U W := by
    rcases hs with hs | hs <;> rcases hs' with hs' | hs'
    · exact m.compatible m h hs hs' hn (fun ne => (ne rfl).elim)
    · exact m.compatible n h hs hs' hn (fun _ => m.partners n h)
    · exact n.compatible m h hs hs' hn (fun _ => n.partners m h)
    · exact n.compatible n h hs hs' hn (fun ne => (ne rfl).elim)
  have bound := h.exchange R pack S available page avoids compatible
  unfold R at bound
  rw [size,Finset.card_singleton] at bound
  omega

end Witness

theorem Marked.unique {e f : Sym2 V} (m : Marked G P T e) (n : Marked G P T f)
    (h : Setup G P) : e = f := by
  obtain ⟨v,z,t,x,w,b,m,rfl,rfl⟩ := m
  obtain ⟨a,i,j,y,u,d,n,eq,rfl⟩ := n
  obtain ⟨rfl,base⟩ := m.source.same n.source h eq
  rcases Sym2.eq_iff.mp base with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · have pg := n.source.flip.page
    have same := m.resid.rigid h m.source m.partner pg
    have hy : y ∈ ({x,z,t} : Finset V) := by rw [← same]; simp
    have := n.source.tip.1.ne
    have := n.source.tip.2.1.ne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    have ex : y = x := by grind
    subst y
    exact (m.impossible n h).elim

end TuzaMarking

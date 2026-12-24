import MarkingExchange

/-!
# Geometry of pages

A fan records an owner, its blue base and one page on that base. The
apex v and tip x are on opposite sides of the base zt. In a graph with
no four-clique, x is nonadjacent to v. This forces a unique base per
active owner and limits collisions between pages of different owners.
-/

noncomputable section
namespace TuzaMarking
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {P : Finset (Finset V)}
  {A B T U W : Finset V} {e : Sym2 V} {v z t x w a b y i j : V}

theorem triple_of_side (ht : G.IsNClique 3 T) (he : s(z,t) ∈ sides T) :
    ∃ v, T = {v,z,t} := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  have hs := side.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  have h : ({a,b,c} : Finset V) = {a,z,t} ∨ ({a,b,c} : Finset V) = {b,z,t} ∨
      ({a,b,c} : Finset V) = {c,z,t} := by
    simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton]
    grind
  rcases h with h | h | h
  · exact ⟨a,h⟩
  · exact ⟨b,h⟩
  · exact ⟨c,h⟩

structure Fan (G : SimpleGraph V) (P : Finset (Finset V)) (v z t x : V) : Prop where
  own : ({v,z,t} : Finset V) ∈ P
  old : G.IsNClique 3 {v,z,t}
  new : G.IsNClique 3 {x,z,t}
  redZ : s(x,z) ∉ support P
  redT : s(x,t) ∉ support P

namespace Fan

theorem adj (p : Fan G P v z t x) : G.Adj v z ∧ G.Adj v t ∧ G.Adj z t :=
  SimpleGraph.is3Clique_triple_iff.mp p.old

theorem tip (p : Fan G P v z t x) : G.Adj x z ∧ G.Adj x t ∧ G.Adj z t :=
  SimpleGraph.is3Clique_triple_iff.mp p.new

theorem flip (p : Fan G P v z t x) : Fan G P v t z x := by
  have swap (u : V) : ({u,t,z} : Finset V) = {u,z,t} := by
    rw [Finset.pair_comm t z]
  exact ⟨by rw [swap]; exact p.own, by rw [swap]; exact p.old,
    by rw [swap]; exact p.new, p.redT, p.redZ⟩

theorem base (p : Fan G P v z t x) : s(z,t) ∈ sides {v,z,t} := by
  rw [sides_three p.old]; simp

theorem leg (p : Fan G P v z t x) : s(v,z) ∈ sides {v,z,t} := by
  rw [sides_three p.old]; simp

theorem baseBlue (p : Fan G P v z t x) : s(z,t) ∈ support P :=
  mem_support.mpr ⟨_,p.own,p.base⟩

theorem legBlue (p : Fan G P v z t x) : s(v,z) ∈ support P :=
  mem_support.mpr ⟨_,p.own,p.leg⟩

theorem opposite (p : Fan G P v z t x) (h : Setup G P) : ¬G.Adj x v := by
  intro hx
  apply h.free {x,v,z,t}
  apply p.old.insert
  simp [hx,p.tip.1,p.tip.2.1]

theorem tip_out (p : Fan G P v z t x) : x ∉ ({v,z,t} : Finset V) := by
  intro hx
  exact p.redZ (mem_support.mpr ⟨_,p.own,side.mpr ⟨hx,by simp,p.tip.1.ne⟩⟩)

theorem apex_out (p : Fan G P v z t x) : v ∉ ({x,z,t} : Finset V) := by
  have hn := p.tip_out
  have := p.adj.1.ne
  have := p.adj.2.1.ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at *
  grind

theorem base_only (p : Fan G P v z t x) (he : e ∈ sides {x,z,t})
    (hp : e ∈ support P) : e = s(z,t) := by
  rw [sides_three p.new] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | he
  · exact (p.redZ hp).elim
  · exact (p.redT hp).elim
  · exact he

theorem page (p : Fan G P v z t x) : Page G P {v,z,t} {x,z,t} := by
  refine ⟨p.new,_,p.base,Finset.ext fun e => ?_⟩
  simp only [Finset.mem_inter,Finset.mem_singleton]
  constructor
  · rintro ⟨he,hp⟩
    exact p.base_only he hp
  · rintro rfl
    exact ⟨by rw [sides_three p.new]; simp,p.baseBlue⟩

end Fan

theorem Page.fan (p : Page G P T U) (h : Setup G P) (ht : T ∈ P) :
    ∃ v z t x, Fan G P v z t x ∧ T = {v,z,t} ∧ U = {x,z,t} := by
  obtain ⟨hu,e,he,eq⟩ := p
  revert he eq
  refine Sym2.inductionOn e fun z t he eq => ?_
  have hm : s(z,t) ∈ sides U ∩ support P := by rw [eq]; simp
  obtain ⟨v,rfl⟩ := triple_of_side (h.pack.1 _ ht) he
  obtain ⟨x,rfl⟩ := triple_of_side hu (Finset.mem_inter.mp hm).1
  have hx := SimpleGraph.is3Clique_triple_iff.mp hu
  have := hx.1.ne
  have := hx.2.1.ne
  have red (a : V) (ha : a = z ∨ a = t) : s(x,a) ∉ support P := by
    intro hp
    have he : s(x,a) ∈ sides {x,z,t} := by
      rw [sides_three hu]; rcases ha with rfl | rfl <;> simp
    have hem := Finset.mem_inter.mpr ⟨he,hp⟩
    rw [eq, Finset.mem_singleton, Sym2.eq_iff] at hem
    grind
  exact ⟨v,z,t,x,⟨ht,h.pack.1 _ ht,hu,red z (.inl rfl),red t (.inr rfl)⟩,rfl,rfl⟩

/-- Two pages of the same owner cannot be edge-disjoint. -/
theorem Page.meet (p : Page G P T U) (q : Page G P T W)
    (h : Setup G P) (ht : T ∈ P) : Meet U W := by
  by_contra hn
  obtain ⟨pack,size⟩ := pack_pair p.1 q.1 hn
  have bound := h.exchange {T} pack (fun _ _ => False) (by
    intro B hb hb' m
    obtain ⟨A,ha,hm⟩ := m
    have he : T = B := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact p.avoids h ht hb hm.symm
      · exact q.avoids h ht hb hm.symm
    exact (hb' (Finset.mem_singleton.mpr he.symm)).elim)
    (by simp) (by simp) (by simp)
  rw [size,Finset.card_singleton] at bound
  omega

namespace Fan

/-- A second page of this owner has the same apex and hence the same base. -/
theorem same (p : Fan G P v z t x) (q : Fan G P w a b y) (h : Setup G P)
    (eq : ({v,z,t} : Finset V) = {w,a,b}) :
    v = w ∧ s(z,t) = s(a,b) := by
  have hv : v ∈ ({w,a,b} : Finset V) := by rw [← eq]; simp
  have hw : w ∈ ({v,z,t} : Finset V) := by rw [eq]; simp
  have ev : v = w := by
    by_cases he : x = y
    · have := p.opposite h
      have := q.tip.1
      have := q.tip.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      grind
    · have pg : Page G P {v,z,t} {y,a,b} := by rw [eq]; exact q.page
      obtain ⟨i,j,hi,hj,hi',hj',hn⟩ := (p.page.meet pg h p.own).vertices
      have hx : x ∉ ({w,a,b} : Finset V) := by rw [← eq]; exact p.tip_out
      have hy : y ∉ ({v,z,t} : Finset V) := by rw [eq]; exact q.tip_out
      have hw' := q.apex_out
      have := p.adj.1.ne
      have := p.adj.2.1.ne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hi' hj' hx hy hw hw'
      grind
  have hz : z ∈ ({w,a,b} : Finset V) := by rw [← eq]; simp
  have ht : t ∈ ({w,a,b} : Finset V) := by rw [← eq]; simp
  have := p.adj.1.ne
  have := p.adj.2.1.ne
  have := p.adj.2.2.ne
  refine ⟨ev,?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hz ht ⊢
  grind

/-- If another owner contains a vertex i of this owner, it omits x.
At the apex this follows from nonadjacency. At the base the side to x
is red and cannot occur on a packed triangle. -/
theorem tip_excluded (p : Fan G P v z t x) (h : Setup G P) (ht : T ∈ P)
    (hi : i ∈ ({v,z,t} : Finset V)) (hi' : i ∈ T) : x ∉ T := by
  intro hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have hn : x ≠ i := by
      intro he
      exact p.tip_out (by rw [he]; simp)
    exact p.opposite h ((h.pack.1 _ ht).isClique hx hi' hn)
  · exact p.redZ (mem_support.mpr ⟨_,ht,side.mpr ⟨hx,hi',p.tip.1.ne⟩⟩)
  · exact p.redT (mem_support.mpr ⟨_,ht,side.mpr ⟨hx,hi',p.tip.2.1.ne⟩⟩)

end Fan

/-- Distinct packed triangles have at most one common vertex. -/
theorem Setup.shared (h : Setup G P) (ht : T ∈ P) (hu : U ∈ P) (hn : T ≠ U)
    (hi : i ∈ T) (hi' : i ∈ U) (hj : j ∈ T) (hj' : j ∈ U) : i = j := by
  by_contra hij
  exact hn (h.pack.2 _ ht _ hu s(i,j) (side.mpr ⟨hi,hj,hij⟩) (side.mpr ⟨hi',hj',hij⟩))

/-- A collision at a shared vertex forces a common tip and both bases
through that vertex. -/
theorem Fan.collision (p : Fan G P v z t x) (q : Fan G P w a b y) (h : Setup G P)
    (hn : ({v,z,t} : Finset V) ≠ {w,a,b})
    (hi : i ∈ ({v,z,t} : Finset V)) (hi' : i ∈ ({w,a,b} : Finset V))
    (m : Meet {x,z,t} {y,a,b}) : x = y ∧ i ≠ v ∧ i ≠ w := by
  have hx := p.tip_excluded h q.own hi hi'
  have hy := q.tip_excluded h p.own hi' hi
  have classify (k : V) (hk : k ∈ ({x,z,t} : Finset V)) (hk' : k ∈ ({y,a,b} : Finset V)) :
      (k = x ∧ k = y) ∨ (k = i ∧ k ≠ v ∧ k ≠ w) := by
    have hv : k ≠ v := fun e => p.apex_out (e ▸ hk)
    have hw : k ≠ w := fun e => q.apex_out (e ▸ hk')
    have h1 : k = x ∨ k ∈ ({v,z,t} : Finset V) := by
      simp only [Finset.mem_insert] at hk ⊢
      exact hk.imp_right Or.inr
    have h2 : k = y ∨ k ∈ ({w,a,b} : Finset V) := by
      simp only [Finset.mem_insert] at hk' ⊢
      exact hk'.imp_right Or.inr
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · exact .inl ⟨rfl,rfl⟩
    · exact (hx h2).elim
    · exact (hy h1).elim
    · exact .inr ⟨h.shared p.own q.own hn h1 h2 hi hi',hv,hw⟩
  obtain ⟨k,l,hk,hl,hk',hl',hne⟩ := m.vertices
  have h1 := classify k hk hk'
  have h2 := classify l hl hl'
  grind

end TuzaMarking

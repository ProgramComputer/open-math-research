import MarkingPages

/-!
# Forced pages on the residual triangles

We work in the original graph throughout. A residual triangle misses all
edges of inactive owners and all bases of pages. The exchange with one
extra triangle forces a common head, even when the choices of pages
are restricted. Repeating it with prescribed choices gives rigidity.
-/

noncomputable section
namespace TuzaMarking
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {P : Finset (Finset V)}
  {A B T U W : Finset V} {v z t x w a b y i j : V}

structure Residual (G : SimpleGraph V) (P : Finset (Finset V)) (A : Finset V) : Prop where
  tri : G.IsNClique 3 A
  active : ∀ T ∈ P, Meet T A → Active G P T
  unpaid : ∀ ⦃v z t x⦄, Fan G P v z t x → s(z,t) ∉ sides A

theorem triangle_eq (h : G.IsNClique 3 A) (hv : v ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (hvz : v ≠ z) (hvw : v ≠ w) (hzw : z ≠ w) : A = {v,z,w} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    grind
  · rw [h.card_eq]
    simp [hvz,hvw,hzw]

/-- A page tip is outside any triangle containing the apex. -/
theorem Fan.tip_misses (p : Fan G P v z t x) (h : Setup G P)
    (ha : G.IsNClique 3 A) (hv : v ∈ A) : x ∉ A := by
  intro hx
  exact p.opposite h (ha.isClique hx hv fun he => p.tip_out (by rw [he]; simp))

/-- The only side of a page not incident to its tip is its paid base. -/
theorem Residual.avoids (r : Residual G P A) (p : Fan G P v z t x)
    (hx : x ∉ A) : ¬Meet {x,z,t} A := by
  rintro ⟨e,he,hf⟩
  rw [sides_three p.new] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact hx (side.mp hf).1
  · exact hx (side.mp hf).1
  · exact r.unpaid p hf

/-- Any touched owner can be oriented so the residual triangle uses vz. -/
theorem Residual.leg (r : Residual G P A) (h : Setup G P) (ht : T ∈ P)
    (m : Meet T A) (p : Page G P T U) :
    ∃ v z t x, Fan G P v z t x ∧ T = {v,z,t} ∧ U = {x,z,t} ∧ v ∈ A ∧ z ∈ A := by
  obtain ⟨v,z,t,x,f,rfl,rfl⟩ := p.fan h ht
  obtain ⟨e,he,hf⟩ := m
  rw [sides_three f.old] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨v,z,t,x,f,rfl,rfl,(side.mp hf).1,(side.mp hf).2.1⟩
  · exact ⟨v,t,z,x,f.flip,by rw [Finset.pair_comm z t],by rw [Finset.pair_comm z t],
      (side.mp hf).1,(side.mp hf).2.1⟩
  · exact (r.unpaid f hf).elim

/-- A packed edge of a residual triangle is a leg in one direction. -/
theorem Residual.orient (r : Residual G P A) (h : Setup G P) (he : s(v,w) ∈ sides A)
    (hp : s(v,w) ∈ support P) :
    (∃ a y, Fan G P v w a y) ∨ (∃ a y, Fan G P w v a y) := by
  obtain ⟨T,ht,hs⟩ := mem_support.mp hp
  obtain ⟨U,p⟩ := r.active _ ht ⟨_,hs,he⟩
  obtain ⟨u,z,t,x,f,rfl,rfl⟩ := p.fan h ht
  rw [sides_three f.old] at hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with hs | hs | hs
  · rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨_,_,f⟩
    · exact .inr ⟨_,_,f⟩
  · rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨_,_,f.flip⟩
    · exact .inr ⟨_,_,f.flip⟩
  · exact (r.unpaid f (hs ▸ he)).elim

/-- Two legs of distinct owners in a triangle meet. If the corresponding
pages collide, the vertex where the legs meet is their common head. -/
theorem Residual.head (r : Residual G P A) (h : Setup G P)
    (p : Fan G P v z t x) (q : Fan G P w a b y)
    (hv : v ∈ A) (hz : z ∈ A) (hw : w ∈ A) (ha : a ∈ A)
    (hn : ({v,z,t} : Finset V) ≠ {w,a,b})
    (m : Meet {x,z,t} {y,a,b}) : a = z ∧ y = x ∧ A = {v,z,w} := by
  have common : ∃ i, (i = v ∨ i = z) ∧ (i = w ∨ i = a) := by
    by_cases h1 : v = w ∨ v = a
    · exact ⟨v,.inl rfl,h1⟩
    by_cases h2 : z = w ∨ z = a
    · exact ⟨z,.inr rfl,h2⟩
    have eq := triangle_eq r.tri hv hz hw p.adj.1.ne (by grind) (by grind)
    rw [eq] at ha
    have := q.adj.1.ne
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    grind
  obtain ⟨i,hi,hj⟩ := common
  have him : i ∈ ({v,z,t} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; grind
  have hjm : i ∈ ({w,a,b} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; grind
  obtain ⟨ex,hiv,hiw⟩ := p.collision q h hn him hjm m
  have ea : a = z := by grind
  have vw : v ≠ w := by
    intro he
    have eq := h.shared p.own q.own hn him hjm (j := v) (by simp) (by simp [he])
    exact hiv eq
  exact ⟨ea,ex.symm,triangle_eq r.tri hv hz hw p.adj.1.ne vw (by grind)⟩

/-- S may prescribe a page on any subset of the touched owners. If each
still has an allowed choice, some two allowed choices collide. -/
theorem Residual.forced (r : Residual G P A) (h : Setup G P)
    (S : Finset V → Finset V → Prop)
    (avail : ∀ T ∈ P, Meet T A → ∃ U, Page G P T U ∧ S T U) :
    ∃ v z w t b x, A = {v,z,w} ∧ Fan G P v z t x ∧ Fan G P w z b x ∧
      S {v,z,t} {x,z,t} ∧ S {w,z,b} {x,z,b} := by
  by_contra no
  let F := fun T U => T ∈ P ∧ Meet T A ∧ Page G P T U ∧ S T U
  have possible (T) (ht : T ∈ P) (_ : T ∉ (∅ : Finset (Finset V)))
      (hm : ∃ B ∈ ({A} : Finset (Finset V)), Meet T B) : ∃ U, F T U := by
    obtain ⟨B,hb,m⟩ := hm
    rw [Finset.mem_singleton.mp hb] at m
    obtain ⟨U,hu⟩ := avail T ht m
    exact ⟨U,ht,m,hu⟩
  have avoids (T U) (hs : F T U) : ∀ B ∈ ({A} : Finset (Finset V)), ¬Meet U B := by
    intro B hb
    rw [Finset.mem_singleton.mp hb]
    obtain ⟨v,z,t,x,p,rfl,rfl,hv,_⟩ := r.leg h hs.1 hs.2.1 hs.2.2.1
    exact r.avoids p (p.tip_misses h r.tri hv)
  have compatible (T U B W) (hs : F T U) (hs' : F B W) (hn : T ≠ B) : ¬Meet U W := by
    intro m
    obtain ⟨v,z,t,x,p,rfl,rfl,hv,hz⟩ := r.leg h hs.1 hs.2.1 hs.2.2.1
    obtain ⟨w,a,b,y,q,rfl,rfl,hw,ha⟩ := r.leg h hs'.1 hs'.2.1 hs'.2.2.1
    obtain ⟨rfl,rfl,eq⟩ := r.head h p q hv hz hw ha hn m
    exact no ⟨_,_,_,_,_,_,eq,p,q,hs.2.2.2,hs'.2.2.2⟩
  have bound := h.exchange ∅ (pack_one r.tri) F possible
    (fun _ _ hs => hs.2.2.1) avoids compatible
  simp at bound

end TuzaMarking

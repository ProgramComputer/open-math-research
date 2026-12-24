import MarkingResidual

/-!
# The marking rule

The direction of a leg is fixed by its owner. A triangle has at most
one common head of two legs. Prescribe a page on each incoming owner and
repeat the collision argument to prove the prescribed pages are forced.
-/

noncomputable section
namespace TuzaMarking
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {P : Finset (Finset V)}
  {A B T U W : Finset V} {v z t x w a b y i j d c u : V}

theorem Fan.no_reverse (p : Fan G P v z t x) (q : Fan G P z v b y)
    (h : Setup G P) : False := by
  have eq := h.pack.2 _ p.own _ q.own _ p.leg (by rw [Sym2.eq_swap]; exact q.leg)
  exact p.adj.1.ne (p.same q h eq).1

theorem Fan.same_leg (p : Fan G P v z t x) (q : Fan G P v z b y)
    (h : Setup G P) : t = b := by
  have eq := h.pack.2 _ p.own _ q.own _ p.leg q.leg
  have ht : t ∈ ({v,z,b} : Finset V) := by rw [← eq]; simp
  have := p.adj.2.1.ne
  have := p.adj.2.2.ne
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  grind

/-- Two different possible heads would orient the edge between them
in both directions. -/
theorem head_unique (h : Setup G P)
    (p : Fan G P v z t x) (q : Fan G P w z b x)
    (p' : Fan G P i a c y) (q' : Fan G P j a d y)
    (eq : ({v,z,w} : Finset V) = {i,a,j}) : a = z := by
  by_contra hn
  have ha : a ∈ ({v,z,w} : Finset V) := by rw [eq]; simp
  have hz : z ∈ ({i,a,j} : Finset V) := by rw [← eq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hz
  have ha' : a = v ∨ a = w := by grind
  have hz' : z = i ∨ z = j := by grind
  rcases ha' with rfl | rfl <;> rcases hz' with rfl | rfl
  · exact p.no_reverse p' h
  · exact p.no_reverse q' h
  · exact q.no_reverse p' h
  · exact q.no_reverse q' h

/-- Fix the page xzb and prescribe any page U at the other owner.
The common head is unchanged. Thus any resulting collision has tip x. -/
theorem Residual.rigid (r : Residual G P {v,z,w}) (h : Setup G P)
    (p : Fan G P v z t x) (q : Fan G P w z b x)
    (g : Page G P {v,z,t} U) : U = {x,z,t} := by
  have vw := (SimpleGraph.is3Clique_triple_iff.mp r.tri).2.1.ne
  have hn : ({v,z,t} : Finset V) ≠ {w,z,b} := fun eq => vw (p.same q h eq).1
  let S := fun T W : Finset V =>
    (T = {v,z,t} → W = U) ∧ (T = {w,z,b} → W = {x,z,b})
  have avail (T) (ht : T ∈ P) (m : Meet T {v,z,w}) : ∃ W, Page G P T W ∧ S T W := by
    by_cases hp : T = {v,z,t}
    · subst T
      exact ⟨_,g,fun _ => rfl,fun e => (hn e).elim⟩
    by_cases hq : T = {w,z,b}
    · subst T
      exact ⟨_,q.page,fun e => (hp e).elim,fun _ => rfl⟩
    obtain ⟨W,hw⟩ := r.active _ ht m
    exact ⟨_,hw,fun e => (hp e).elim,fun e => (hq e).elim⟩
  obtain ⟨i,a,j,c,d,y,eq,p',q',sp,sq⟩ := r.forced h S avail
  obtain rfl := head_unique h p q p' q' eq
  have hi : i ∈ ({v,a,w} : Finset V) := by rw [eq]; simp
  have hj : j ∈ ({v,a,w} : Finset V) := by rw [eq]; simp
  have hv : v ∈ ({i,a,j} : Finset V) := by rw [← eq]; simp
  have hw : w ∈ ({i,a,j} : Finset V) := by rw [← eq]; simp
  have := p.adj.1.ne
  have := q.adj.1.ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hv hw
  have order : i = v ∧ j = w ∨ i = w ∧ j = v := by grind
  have finish {c d} (p' : Fan G P v a c y) (q' : Fan G P w a d y)
      (hp : S {v,a,c} {y,a,c}) (hq : S {w,a,d} {y,a,d}) : U = {x,a,t} := by
    obtain rfl := p.same_leg p' h
    obtain rfl := q.same_leg q' h
    have hy : y ∈ ({x,a,b} : Finset V) := by rw [← hq.2 rfl]; simp
    have := q'.tip.1.ne
    have := q'.tip.2.1.ne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    have ey : y = x := by grind
    rw [← hp.1 rfl,ey]
  rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact finish p' q' sp sq
  · exact finish q' p' sq sp


/-- Mark the leg vz entering the common head if the connector vw is red
or is a leg pointing out of v. -/
structure Witness (G : SimpleGraph V) (P : Finset (Finset V)) (v z t x w b : V) : Prop where
  source : Fan G P v z t x
  partner : Fan G P w z b x
  resid : Residual G P {v,z,w}
  out : s(v,w) ∈ support P → ∃ c y, Fan G P v w c y

def Marked (G : SimpleGraph V) (P : Finset (Finset V)) (T : Finset V) (e : Sym2 V) : Prop :=
  ∃ v z t x w b, Witness G P v z t x w b ∧ T = {v,z,t} ∧ e = s(v,z)

theorem Witness.single (m : Witness G P v z t x w b) (h : Setup G P) :
    ¬Multiple G P {v,z,t} := by
  rintro ⟨U,W,hu,hw,hn⟩
  exact hn ((m.resid.rigid h m.source m.partner hu).trans
    (m.resid.rigid h m.source m.partner hw).symm)

theorem swap_triple (a b c : V) : ({a,b,c} : Finset V) = {c,b,a} := by
  ext
  simp only [Finset.mem_insert, Finset.mem_singleton]
  grind

theorem Residual.mark (r : Residual G P A) (h : Setup G P) :
    ∃ T ∈ P, ∃ e ∈ sides T, Marked G P T e ∧ e ∈ sides A := by
  obtain ⟨v,z,w,t,b,x,rfl,p,q,_,_⟩ :=
    r.forced h (fun _ _ => True) (fun T ht hm => by simpa [Active] using r.active T ht hm)
  have he : s(v,w) ∈ sides {v,z,w} := by rw [sides_three r.tri]; simp
  by_cases out : s(v,w) ∈ support P → ∃ c y, Fan G P v w c y
  · exact ⟨_,p.own,_,p.leg,⟨_,_,_,_,_,_,⟨p,q,r,out⟩,rfl,rfl⟩,
      by rw [sides_three r.tri]; simp⟩
  · have rev : s(w,v) ∈ support P → ∃ c y, Fan G P w v c y := by
      intro hp
      rw [Sym2.eq_swap] at hp
      exact (r.orient h he hp).resolve_left (fun h' => out fun _ => h')
    have r' : Residual G P {w,z,v} := by rw [swap_triple]; exact r
    exact ⟨_,q.own,_,q.leg,⟨_,_,_,_,_,_,⟨q,p,r',rev⟩,rfl,rfl⟩,
      by rw [sides_three r.tri,Sym2.eq_swap (a := w) (b := z)]; simp⟩

end TuzaMarking

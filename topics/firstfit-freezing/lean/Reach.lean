import Surplus

/-! Grow reachable slot sets outside a maximizing group's neighborhood.
Paths are simple throughout. Each extension uses a fresh slot. -/
namespace Booking
open Finset

def Reach (F : Offers) (a : State) (i : ℕ) (U : Finset ℕ) (d : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s ∈ S, s ∉ U ∧ ∃ r V f, r ≤ d ∧ V ⊆ S ∧ Path F a i r s V f

def Far (F : Offers) (a : State) (i D : ℕ) : Prop :=
  ∀ r f, Augment F a i r f → D < r

variable {F : Offers} {a : State} {i D k d L : ℕ} {S U X : Finset ℕ}

lemma Reach.occupied (h : Reach F a i U d S) (far : Far F a i D) (le : d ≤ D) :
    S ⊆ a.jobs.image a.loc := by
  intro s hs
  obtain ⟨_,r,V,f,e,_,p⟩ := h s hs
  by_contra free
  exact (far r f ⟨s,V,p,free⟩).not_ge (e.trans le)

lemma grow (ok : Feasible F a) (hx : X ⊆ a.jobs)
    (e : phi F a k + k*(slots F a X).card = (k+1)*X.card)
    (far : Far F a i D) (h : Reach F a i (slots F a X) d S) (le : d ≤ D) :
    ∃ T, Reach F a i (slots F a X) (d+1) T ∧ S ⊆ T ∧
      (k+1)*S.card ≤ k*T.card := by
  let Y := a.jobs.filter fun j => a.loc j ∈ S
  have hy : Y ⊆ a.jobs := filter_subset _ _
  have occ := h.occupied far le
  have covers : S ⊆ Y.image a.loc := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (occ hs)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,hs⟩)
  have dis : Disjoint Y X := by
    refine disjoint_left.mpr ?_
    intro j jy jx
    exact (h (a.loc j) (mem_filter.mp jy).2).1 (mem_biUnion.mpr ⟨j,jx,own ok (hy jy)⟩)
  let T := slots F a Y \ slots F a X
  have inc : S ⊆ T := by
    intro s hs
    obtain ⟨j,hj,ej⟩ := mem_image.mp (covers hs)
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,hj,?_⟩,(h s hs).1⟩
    rw [← ej]
    exact own ok (hy hj)
  refine ⟨T,?_,inc,(Nat.mul_le_mul_left (k+1) ((card_le_card covers).trans card_image_le)).trans
    (expand hx e hy dis)⟩
  intro t ht
  obtain ⟨hty,htx⟩ := mem_sdiff.mp ht
  refine ⟨htx,?_⟩
  by_cases old : t ∈ S
  · obtain ⟨_,r,V,f,hr,sub,p⟩ := h t old
    exact ⟨r,V,f,by omega,fun _ hv => inc (sub hv),p⟩
  obtain ⟨j,hj,edge⟩ := mem_biUnion.mp hty
  obtain ⟨_,r,V,f,hr,sub,p⟩ := h (a.loc j) (mem_filter.mp hj).2
  obtain ⟨useEdge,ft⟩ := movable p.future edge
  exact ⟨r+1,insert t V,put f j t,Nat.succ_le_succ hr,insert_subset ht (fun _ hv => inc (sub hv)),
    p.push (hy hj) rfl useEdge ft (fun hm => old (sub hm))⟩

/-- The original set contributes at least its size divided by k at each step. -/
lemma segment (ok : Feasible F a) (hx : X ⊆ a.jobs)
    (e : phi F a k + k*(slots F a X).card = (k+1)*X.card)
    (far : Far F a i D) (h : Reach F a i (slots F a X) d S)
    (n : ℕ) (le : d+n ≤ D) :
    ∃ T, Reach F a i (slots F a X) (d+n) T ∧ S ⊆ T ∧
      (k+n)*S.card ≤ k*T.card := by
  induction n with
  | zero => exact ⟨S,h,Subset.rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨T,reach,inc,bnd⟩ := ih (by omega)
    obtain ⟨V,reach',inc',bnd'⟩ := grow ok hx e far reach (by omega)
    refine ⟨V,reach',fun _ j => inc' (inc j),?_⟩
    rw [Nat.succ_mul] at bnd'
    rw [Nat.add_succ,Nat.succ_mul]
    exact (Nat.add_le_add bnd (card_le_card inc)).trans bnd'

lemma confined (ok : Feasible F a) (hx : X ⊆ a.jobs)
    (e : phi F a k + k*(slots F a X).card = (k+1)*X.card)
    (future : ∀ s ∈ F i, a.now < s) (pos : 0 < k) (room : a.jobs.card < 2^L)
    (far : Far F a i (k*L)) : F i ⊆ slots F a X := by
  intro s hs
  by_contra outside
  have levels : ∀ j ≤ L, ∃ S, Reach F a i (slots F a X) (k*j) S ∧ 2^j ≤ S.card := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨{s},?_,by simp⟩
      intro t ht
      obtain rfl := mem_singleton.mp ht
      exact ⟨outside,0,{s},put a.loc i s,Nat.zero_le _,Subset.rfl,.start hs (future s hs)⟩
    | succ j ih =>
      obtain ⟨S,rs,sz⟩ := ih (by omega)
      have limit := Nat.mul_le_mul_left k hj
      rw [Nat.mul_succ] at limit ⊢
      obtain ⟨T,rt,_,gr⟩ := segment ok hx e far rs k limit
      refine ⟨T,rt,?_⟩
      rw [Nat.add_mul,← Nat.mul_add] at gr
      have dbl := Nat.le_of_mul_le_mul_left gr pos
      rw [pow_succ,Nat.mul_two]
      exact (Nat.add_le_add sz sz).trans dbl
  obtain ⟨S,r,h⟩ := levels L le_rfl
  exact room.not_ge (h.trans ((card_le_card (r.occupied far le_rfl)).trans card_image_le))

end Booking

import Both

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

variable {a d : Scale}

/-- A nonopening comparison move either adds to an active bin
or leaves the active multiset unchanged. -/
inductive Change (x : ℝ) : Bins → Bins → Prop
  | skip (B : Bins) : Change x B B
  | fill (v : ℝ) (R : Bins) : Change x (v ::ₘ R) ((v+x) ::ₘ R)

theorem followAdd (x : ℝ) (e : v ::ₘ R = B+P) :
    ∃ L U, (v+x) ::ₘ R = L+U ∧ Change x B L := by
  have hv : v ∈ B+P := e ▸ mem_cons_self ..
  rcases mem_add.mp hv with h|h
  · obtain ⟨K,rfl⟩ := extract h
    rw [cons_add,cons_inj_right] at e
    exact ⟨(v+x) ::ₘ K,P,by rw [cons_add,e],.fill ..⟩
  obtain ⟨K,rfl⟩ := extract h
  rw [add_cons,cons_inj_right] at e
  exact ⟨B,(v+x) ::ₘ K,by rw [add_cons,e],.skip _⟩

theorem Change.cost (a : Scale) (hx : 0 < x) (j : Change x B L) :
    debt a B ≤ debt a L + 1 ∧ debt a B ≤ debt a L + a.r*x := by
  cases j with
  | skip => exact ⟨by linarith,by linarith [mul_pos a.pos hx]⟩
  | fill v R =>
    rw [dcons,dcons]
    constructor
    · linarith [le_oneF a (v+x),nonnegF a v]
    linarith [deltaF a v hx]

theorem Change.keep (hx : 0 < x) (j : Change x B L) (h : All a.t B) :
    All a.t L := by
  cases j with
  | skip => exact h
  | fill =>
    rw [all_cons] at h ⊢
    exact ⟨by linarith [h.1],h.2⟩

theorem Change.single (hx : 0 < x) (j : Change x (v ::ₘ R) L) (h : All a.t R) :
    ∃ w S, L = w ::ₘ S ∧ v ≤ w ∧ (w = v ∨ w = v+x) ∧ All a.t S := by
  generalize e : v ::ₘ R = B at j
  cases j with
  | skip => exact ⟨v,R,e.symm,le_rfl,Or.inl rfl,h⟩
  | fill z Y =>
    rcases cons_eq_cons.mp e with ⟨rfl,rfl⟩|⟨_,K,rfl,rfl⟩
    · exact ⟨v+x,R,rfl,by linarith,Or.inr rfl,h⟩
    rw [all_cons] at h
    exact ⟨v,(z+x) ::ₘ K,cons_swap ..,le_rfl,Or.inl rfl,
      all_cons.mpr ⟨by linarith [h.1],h.2⟩⟩

theorem Change.escape (hB : UnitLoads B) (hx : a.t < x) (j : Change x B L)
    (e : Exception a u B) : Exception a u L := by
  have hx' : 0 < x := by linarith [a.lo]
  rcases e with h|⟨v,R,rfl,k,r⟩
  · exact .inl (j.keep hx' h)
  obtain ⟨w,S,rfl,_,g,s⟩ := j.single hx' r
  rcases g with rfl|rfl
  · exact .inr ⟨_,S,rfl,k,s⟩
  exact .inl (all_cons.mpr ⟨by linarith [(forall_mem_cons.mp hB).1.1],s⟩)

theorem Change.bounded (hx : 0 < x) (j : Change x B L)
    (l : u < 1-a.t) (e : Exception a u B) :
    (u+x < 1-a.t → Exception a (u+x) L) ∧
    H a B u + debt a B ≤ H a L (u+x) + debt a L := by
  rcases e with h|⟨v,R,rfl,k,r⟩
  · have hh := j.keep hx h
    refine ⟨fun _ => Or.inl hh,?_⟩
    rw [lowH l h,fullDebt h,fullDebt hh]
    linarith [nonnegH a L (u+x)]
  obtain ⟨w,S,rfl,_,g,s⟩ := j.single hx r
  have hw : w ≤ u+x := by rcases g with eq|eq <;> linarith
  refine ⟨fun _ => Or.inr ⟨w,S,rfl,hw,s⟩,?_⟩
  have nv : ¬All a.t (v ::ₘ R) := by rw [all_cons];intro b;linarith [a.lo,b.1]
  rw [activeH l nv,dcons,dcons,fullDebt r,fullDebt s,lowF (show v ≤ 1-a.t by linarith)]
  rcases lt_or_ge (u+x) (1-a.t) with p|p
  · have nw : ¬All a.t (w ::ₘ S) := by rw [all_cons];intro b;linarith [a.lo,b.1]
    rw [activeH p nw,lowF (show w ≤ 1-a.t by linarith)]
  linarith [baseH (a:=a) (B:=w ::ₘ S) (Or.inl p),monoF a hw]

end WorstFit
end

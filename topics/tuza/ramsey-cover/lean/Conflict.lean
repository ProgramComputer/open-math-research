import Budgets
open scoped Classical
namespace TriangleThreshold
open Finset
noncomputable section
variable {V E : Type*} {G : Graph V E} {N t i : ℕ} {w : E → ℕ}

variable {e f g : E} {a b c : V}

theorem Pair.flip (h : Pair G e a b) : Pair G e b a := h.symm

private theorem same {d : V} (h : Pair G e a b) (j : Pair G e c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold Pair at *
  grind

private theorem distinct (p : Pair G e a b) (h : e ∈ G.edges) : a ≠ b := by
  have u := G.different e h
  unfold Pair at p
  grind

lemma Triangle.next (h : Triangle G e f g) : Triangle G f g e := by
  obtain ⟨x,y,z,h,k,l⟩ := h
  exact ⟨y,z,x,k,l,h⟩

lemma Triangle.rev (h : Triangle G e f g) : Triangle G f e g := by
  obtain ⟨x,y,z,h,k,l⟩ := h
  exact ⟨z,y,x,k.flip,h.flip,l.flip⟩

def Adj (G : Graph V E) (w : E → ℕ) (i : ℕ) (e f : E) : Prop :=
  ∃ r ∈ G.edges, w r ≤ i ∧ Triangle G e f r

private theorem geometry {r s u : E} (he : e ∈ G.edges) (hf : f ∈ G.edges)
    (hg : g ∈ G.edges) (hr : r ∈ G.edges) (hs : s ∈ G.edges) (hu : u ∈ G.edges)
    (x : Triangle G e f r) (y : Triangle G f g s) (z : Triangle G g e u) :
    Triangle G e f g ∨ Triangle G r s u := by
  obtain ⟨a,b,c,ab,bc,ca⟩ := x
  obtain ⟨d,l,h,dl,lh,hd⟩ := y
  obtain ⟨p,q,j,pq,qj,jp⟩ := z
  have A := same bc dl
  have B := same lh pq
  have C := same ab qj
  have D := distinct ab he
  have H := distinct bc hf
  have F := distinct ca hr
  have X := distinct lh hg
  have Y := distinct hd hs
  have Z := distinct jp hu
  by_cases v : l = b
  · have rem : d = c ∧ p = h ∧ j = a := by grind
    obtain ⟨rfl,rfl,rfl⟩ := rem
    exact Or.inr ⟨_,_,_,ca.flip,hd.flip,jp.flip⟩
  · have rem : l = c ∧ h = a := by grind
    obtain ⟨rfl,rfl⟩ := rem
    exact Or.inl ⟨h,b,l,ab,bc,lh⟩

lemma conflict_free {Q : Finset E} {C : Finset V}
    (hw : Weight G w N) (hi : i < 3*N)
    (hq : ∀ e ∈ Q, e ∈ G.edges ∧ crosses G C e) :
    TriangleFreeOn Q (Adj G w i) := by
  have cycle : ∀ e ∈ Q, ∀ f ∈ Q, ∀ g ∈ Q, Adj G w i e f → Adj G w i f g →
      ¬Adj G w i g e := by
    rintro e he f hf g hg ⟨r,hr,h1,x⟩ ⟨s,hs,h2,y⟩ ⟨u,hu,h3,z⟩
    rcases geometry (hq e he).1 (hq f hf).1 (hq g hg).1 hr hs hu x y z with T | T
    · exact two_colors T (hq e he).2 (hq f hf).2 (hq g hg).2
    · have := hw r hr s hs u hu T
      omega
  refine ⟨fun e he a => cycle e he e he e he a a a, ?_, cycle⟩
  rintro e _ f _ ⟨r,hr,h,u⟩
  exact ⟨r,hr,h,u.rev⟩

end
end TriangleThreshold

import Opening

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

variable {a d : Scale}

theorem noLight (B : Bins) (h : All (1-a.t) W) : Guard a W B :=
  fun v hv k => (not_lt.mpr (h v hv) k).elim

theorem noLoss (B P : Bins) (h : All (1-a.t) W) :
    budget a B W = budget a P W := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons v R ih =>
    rw [all_cons] at h
    rw [bcons,bcons,ih h.2]
    simp [H,not_lt.mpr h.1]

theorem untouched (p : Plan a d x B) (g : Guard a W B) (hf : ∀ v ∈ W, 1 < v+x) :
    Guard d W (x ::ₘ B) ∧ budget a B W ≤ budget d (x ::ₘ B) W := by
  rcases le_or_gt x (1/2) with k|k
  · have h : All (1/2) W := fun v hv => by linarith [hf v hv]
    exact ⟨guard_high _ _ h,increaseBudget _ _ p.desc h⟩
  have e : a = d := p.change.elim id (fun j => by linarith [d.lo,j.1])
  subst a
  rcases le_or_gt d.t x with h|h
  · exact ⟨fun v hv lo => (g v hv lo).grow h,
      le_of_eq (sameBudget W (by rw [all_cons]; simp [h]))⟩
  have hc : All (1-d.t) W := fun v hv => by linarith [hf v hv]
  exact ⟨noLight _ hc,le_of_eq (noLoss _ _ hc)⟩

theorem usedOp (p : Plan a d x B) (k : 1/3 < x) (fit : u+x ≤ 1)
    (hu : 0 < u) (hf : ∀ v ∈ B, 1 < v+x)
    (g : u < 1-a.t → Exception a u B) :
    H a B u + (1+F d x) ≤ H d (x ::ₘ B) (u+x) := by
  rcases lt_or_ge u (1-a.t) with l|l
  · rw [lowH l (locked (g l) hf fit),zero_add]
    exact op_base _ _ (by linarith)
  have h : u ≤ a.t := by linarith [p.fit]
  have e : H a B u = 1+F a u := by rw [midH B l h,midF l h]
  rw [e,highH _ (show d.t < u+x by linarith [a.hi,d.hi])]
  linarith [p.symm fit l]

theorem opGuard (p : Plan a d x B) (h : x ≤ u) (l : u < 1-d.t) :
    Exception d u (x ::ₘ B) :=
  .inr ⟨x,B,rfl,h,p.small (lt_of_le_of_lt h l)⟩

theorem accountOp (d : Scale) (hw : Valid W) (acc : ∀ a, Account a W C)
    (hf : ∀ v ∈ C, 1 < v+x) (k : 1/3 < x) (m : Step true x W U) :
    Account d U (x ::ₘ C) := by
  obtain ⟨a,B,P,e,g,b,p⟩ := plan d acc hf k
  refine ⟨x ::ₘ B,P,by rw [cons_add,e],?_⟩
  rw [num_cons,dcons,p.stable]
  cases m with
  | start _ hw' =>
    obtain ⟨gg,hh⟩ := untouched p g hw'
    refine ⟨guard_cons gg (opGuard p le_rfl),?_⟩
    rw [bcons]
    linarith [op_base d B (le_refl x)]
  | add u L fit pick =>
    have hl := restHeavy hw (pick rfl)
    refine ⟨guard_cons (guard_high _ _ hl) (opGuard p (by linarith [hw.head.1])),?_⟩
    rw [bcons] at b
    rw [bcons]
    have h := usedOp p k fit hw.head.1 (forcedPart hf e) (g _ (mem_cons_self ..))
    linarith [increaseBudget B (x ::ₘ B) p.desc hl]

end WorstFit
end

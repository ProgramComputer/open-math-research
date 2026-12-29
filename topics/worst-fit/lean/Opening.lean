import Volume

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

variable {a d : Scale}

theorem restHeavy (h : Valid (u ::ₘ W)) (p : ∀ v ∈ W, u ≤ v) :
    All (1/2) W := by
  intro v hv
  linarith [h.sep _ _ rfl v hv,p v hv]

theorem tiny_account (a : Scale) (hf : ∀ v ∈ C, 1 < v+x) (k : x ≤ 1/3)
    (hw : Valid W) (h : Valid U) (m : Step true x W U) (vol : U.sum = C.sum+x) :
    Account a U (x ::ₘ C) := by
  have all : All x U := by
    cases m with
    | start _ hf' =>
      rw [all_cons]
      exact ⟨le_rfl,fun v hv => by linarith [hf' v hv]⟩
    | add u L _ pick =>
      have hh := restHeavy hw (pick rfl)
      rw [all_cons]
      exact ⟨by linarith [hw.head.1],hh.down (by linarith)⟩
  refine ⟨x ::ₘ 0,C,by simp,?_,?_⟩
  · exact fun u hu _ => Or.inr ⟨x,0,rfl,all u hu,all_zero⟩
  rw [num_cons,dcons,dzero,lowF (show x ≤ 1-a.t by linarith [a.hi])]
  linarith [tiny_budget a hf k h m.positive vol]

structure Plan (a d : Scale) (x : ℝ) (B : Bins) : Prop where
  desc : d.t ≤ a.t
  fit : 1-x ≤ a.t
  change : a = d ∨ (x < 1-d.t ∧ All a.t B)
  small : x < 1-d.t → All d.t B

theorem plan (d : Scale) (acc : ∀ a, Account a W C) (hf : ∀ v ∈ C, 1 < v+x)
    (h : 1/3 < x) :
    ∃ a B P, C = B+P ∧ Guard a W B ∧ 2*num C ≤ budget a B W + debt a B ∧
      Plan a d x B := by
  rcases lt_or_ge x (1-d.t) with k|k
  · obtain ⟨a,ha,g⟩ := prepScale hf h (by linarith [d.lo])
    obtain ⟨B,P,e,g',b⟩ := acc a
    have gg : All a.t B := fun v hv => g v (e ▸ mem_add.mpr (Or.inl hv))
    exact ⟨a,B,P,e,g',b,by linarith,ha.le,.inr ⟨k,gg⟩,fun _ => gg.down (by linarith)⟩
  obtain ⟨B,P,e,g,b⟩ := acc d
  exact ⟨d,B,P,e,g,b,le_rfl,by linarith,.inl rfl,fun h' => (not_lt.mpr k h').elim⟩

theorem Plan.stable (p : Plan a d x B) : debt d B = debt a B := by
  rcases p.change with rfl|⟨_,h⟩
  · rfl
  rw [fullDebt h,fullDebt (h.down p.desc)]

theorem Plan.symm (p : Plan a d x B) (fit : u + x ≤ 1) (k : 1-a.t ≤ u) :
    F a u + F d x ≤ 1 := by
  have dx : F d x ≤ F a x := by
    rcases p.change with rfl|⟨h,_⟩
    · exact le_rfl
    exact decreaseF p.desc (by linarith [d.lo])
  have hu : u ≤ a.t := by linarith [p.fit]
  have hx : x ≤ a.t := by linarith
  have e := mul_le_mul_of_nonneg_left fit a.pos.le
  rw [midF k hu]
  rw [midF (show 1-a.t ≤ x by linarith [p.fit]) hx] at dx
  unfold lin at *
  linarith

theorem op_base (d : Scale) (B : Bins) (h : x ≤ u) :
    1 + F d x ≤ H d (x ::ₘ B) u := by
  have p : 1-d.t ≤ u ∨ ¬All d.t (x ::ₘ B) := by
    by_cases l : 1-d.t ≤ u
    · exact Or.inl l
    refine Or.inr ?_
    rw [all_cons]
    intro k
    linarith [d.lo,k.1]
  exact (add_le_add_right (monoF d h) _).trans (baseH p)

theorem Exception.grow (g : Exception a u B) (h : a.t ≤ x) :
    Exception a u (x ::ₘ B) := by
  rcases g with h'|⟨v,R,rfl,k,l⟩
  · exact Or.inl (all_cons.mpr ⟨h,h'⟩)
  exact Or.inr ⟨v,x ::ₘ R,cons_swap ..,k,all_cons.mpr ⟨h,l⟩⟩

theorem sameH (h : All a.t B ↔ All a.t P) : H a B u = H a P u := by simp [H,h]
theorem sameBudget (W : Bins) (h : All a.t B ↔ All a.t P) :
    budget a B W = budget a P W := by
  unfold budget
  rw [show H a B = H a P by funext v; exact sameH h]

end WorstFit
end

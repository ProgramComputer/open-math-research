import Changes

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

variable {a d : Scale}

theorem resetAccount (a : Scale) (h : 2*num C ≤ 3*num W)
    (hw : ∀ v ∈ W, a.t < v) : Account a W C := by
  refine ⟨0,C,zero_add C |>.symm,fun _ _ _ => Or.inl all_zero,?_⟩
  rw [fullBudget a _ hw,dzero,add_zero]
  exact h

theorem oldLoss (a : Scale) (B L : Bins) (hw : Valid W) :
    budget a B W ≤ budget a L W + 1 := by
  by_cases k : All (1-a.t) W
  · rw [noLoss B L k]; linarith
  obtain ⟨v,hv⟩ := not_forall.mp k
  obtain ⟨hv,g⟩ := Classical.not_imp.mp hv
  obtain ⟨R,rfl⟩ := extract hv
  have l : v < 1-a.t := lt_of_not_ge g
  have hh : All (1/2) R := fun w hw' => by linarith [a.lo,hw.sep _ _ rfl w hw']
  have t : H a B v ≤ 1 := by
    by_cases r : All a.t B
    · rw [lowH l r];norm_num
    rw [activeH l r]
  rw [bcons,bcons]
  linarith [increaseBudget B L (le_refl a.t) hh,nonnegH a L v]

theorem openingPaid (j : Change x B L) (hw : Valid W) (hB : UnitLoads B)
    (g : Guard a W B) (hf : ∀ v ∈ W, 1 < v+x) (k : 1-a.t ≤ x) (hx : 0 < x) :
    Guard a (x ::ₘ W) L ∧
    budget a B W + debt a B ≤ budget a L (x ::ₘ W) + debt a L := by
  constructor
  · refine guard_cons ?_ (fun l => (not_lt.mpr k l).elim)
    intro v hv l
    exact j.escape hB (by linarith [hf v hv]) (g v hv l)
  rw [bcons]
  rcases lt_or_ge a.t x with t|t
  · rw [highH _ t]
    linarith [oldLoss a B L hw,(j.cost a hx).1]
  have hh : All (1-a.t) W := fun v hv => by linarith [hf v hv]
  rw [noLoss B L hh]
  linarith [baseH (a:=a) (B:=L) (Or.inl k),nonnegF a x,(j.cost a hx).1]

theorem paidMid (j : Change x B L) (k : 1-a.t ≤ u) (h : u ≤ a.t) (hx : 0 < x) :
    H a B u + debt a B ≤ H a L (u+x) + debt a L := by
  rw [midH B k h]
  rcases lt_or_ge a.t (u+x) with t|t
  · rw [highH _ t]
    have b := le_oneF a u
    rw [midF k h] at b
    linarith [(j.cost a hx).1]
  rw [midH _ (by linarith) t]
  unfold lin
  linarith [(j.cost a hx).2]

theorem stepPaid (hw : Valid W) (hc : Valid (v ::ₘ R)) (m : Step true x W U)
    (acc : Account a W (v ::ₘ R)) (count : 2*num (v ::ₘ R) ≤ 3*num W) (hx : 0 < x) :
    Account a U ((v+x) ::ₘ R) := by
  obtain ⟨B,P,e,g,h⟩ := acc
  obtain ⟨L,T,el,j⟩ := followAdd x e
  have hb : UnitLoads B := fun w hw' => hc.unit w (e ▸ mem_add.mpr (Or.inl hw'))
  rw [num_cons] at h count
  cases m with
  | start _ hf =>
    rcases lt_or_ge x (1-a.t) with k|k
    · have tall : ∀ v ∈ W, a.t < v := fun v hv => by linarith [hf v hv]
      refine ⟨0,_,(zero_add _).symm,fun _ _ _ => Or.inl all_zero,?_⟩
      rw [num_cons,bcons,fullBudget a _ tall,dzero]
      linarith [nonnegH a 0 x]
    obtain ⟨gg,b⟩ := openingPaid j hw hb g hf k hx
    exact ⟨L,T,el,gg,by rw [num_cons];exact h.trans b⟩
  | add u W' _ pick =>
    rw [num_cons] at count
    rcases lt_or_ge a.t u with k|k
    · apply resetAccount
      · rw [num_cons,num_cons];exact count
      rw [forall_mem_cons]
      exact ⟨by linarith,fun w hw' => by linarith [pick rfl w hw']⟩
    have hh := restHeavy hw (pick rfl)
    have h' : (u+x < 1-a.t → Exception a (u+x) L) ∧
        H a B u + debt a B ≤ H a L (u+x) + debt a L := by
      rcases lt_or_ge u (1-a.t) with q|q
      · exact j.bounded hx q (g u (mem_cons_self ..) q)
      exact ⟨fun _ => by linarith,paidMid j q k hx⟩
    refine ⟨L,T,el,guard_cons (guard_high _ _ hh) h'.1,?_⟩
    rw [bcons] at h
    rw [num_cons,bcons]
    linarith [h'.2,increaseBudget B L (le_refl a.t) hh]

end WorstFit
end

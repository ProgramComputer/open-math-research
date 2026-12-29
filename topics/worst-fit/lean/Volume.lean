import LastOpening

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

variable {a d : Scale}

theorem sum_upper (h : Valid W) : W.sum ≤ num W := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons v R ih => rw [num_cons,sum_cons]; linarith [h.head.2,ih h.tail]

theorem tiny_volume (hf : ∀ v ∈ C, 1 < v+x) (k : x ≤ 1/3) (hC : C ≠ 0) :
    2 * num C + 1 < 3 * (C.sum + x) := by
  induction C using Multiset.induction_on with
  | empty => exact False.elim (hC rfl)
  | cons u R ih =>
    rw [forall_mem_cons] at hf
    rw [sum_cons,num_cons]
    by_cases r : R = 0
    · subst R
      rw [num_zero,sum_zero]
      linarith [hf.1]
    linarith [hf.1, ih hf.2 r]

theorem tiny_count (hf : ∀ v ∈ C, 1 < v+x) (k : x ≤ 1/3)
    (h : Valid U) (he : 1 ≤ num U) (vol : U.sum = C.sum+x) :
    2*num (x ::ₘ C) ≤ 3*num U := by
  by_cases r : C = 0
  · rw [r,num_cons,num_zero]
    linarith
  apply rounded
  rw [num_cons]
  linarith [tiny_volume hf k r,sum_upper h]

theorem heavy_budget (B : Bins) (h : Valid W) (hh : All (1/2) W) :
    3 * W.sum ≤ budget a B W := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons u R ih =>
    rw [all_cons] at hh
    have e : 3 * u ≤ H a B u := by
      rcases lt_or_ge a.t u with k|k
      · rw [highH B k]; linarith [h.head.2]
      rw [midH B (by linarith [a.lo,hh.1]) k]
      unfold lin
      linarith [mul_le_mul_of_nonneg_right a.fast (show 0 ≤ u-1/2 by linarith [hh.1])]
    rw [sum_cons,bcons]
    linarith [ih h.tail hh.2]

theorem paired_budget (B : Bins) (hw : Valid (u ::ₘ v ::ₘ W)) (l : u < 1/2)
    (hv : v ≤ a.t) : 3 * (u ::ₘ v ::ₘ W).sum ≤ budget a B (u ::ₘ v ::ₘ W) := by
  have h := hw.sep _ _ rfl
  rw [forall_mem_cons] at h
  have hh : All (1/2) W := fun w hw' => by linarith [h.2 w hw']
  have ku : u ≤ a.t := by linarith [a.lo]
  have kv : 1-a.t ≤ v := by linarith [h.1,a.lo]
  rw [bcons,bcons,midH B (by linarith [h.1]) ku,midH B kv hv,sum_cons,sum_cons]
  unfold lin
  linarith [heavy_budget (a:=a) B hw.tail.tail hh,
    mul_le_mul_of_nonneg_right a.fast (show 0 ≤ u+v-1 by linarith [h.1])]

/-- One small bin can lose less than half a unit against volume.
The target is integral. -/
theorem lone_budget (hw : Valid (u ::ₘ W)) (l : u < 1/2)
    (hh : ∀ v ∈ W, a.t < v) (k : ¬ All a.t B)
    (r : 2*num C + 1 < 3 * (u ::ₘ W).sum) :
    2*num C + 1 ≤ budget a B (u ::ₘ W) := by
  rw [sum_cons] at r
  have j : 2*num C < 3*num W + 1 := by linarith [sum_upper hw.tail]
  rw [bcons,fullBudget a B hh]
  linarith [rounded j,baseH (a:=a) (u:=u) (Or.inr k),nonnegF a u]

theorem tiny_budget (a : Scale) (hf : ∀ v ∈ C, 1 < v+x) (k : x ≤ 1/3)
    (h : Valid U) (he : 1 ≤ num U) (vol : U.sum = C.sum+x) :
    2*num C + 1 ≤ budget a (x ::ₘ 0) U := by
  have nex : ¬ All a.t (x ::ₘ 0) := by
    rw [all_cons]; intro h'; linarith [h'.1,a.lo]
  by_cases r : C = 0
  · rw [r,num_zero]
    clear vol
    induction U using Multiset.induction_on with
    | empty => rw [num_zero] at he; linarith
    | cons v R prev =>
      have z : 0 ≤ budget a (x ::ₘ 0) R := by
        clear he h prev
        induction R using Multiset.induction_on with
        | empty => simp
        | cons w L ih => rw [bcons]; exact add_nonneg (nonnegH ..) ih
      rw [bcons]
      linarith [baseH (a:=a) (u:=v) (Or.inr nex),nonnegF a v]
  have m : 2*num C+1 < 3*U.sum := by rw [vol]; exact tiny_volume hf k r
  by_cases e : All (1/2) U
  · exact m.le.trans (heavy_budget _ h e)
  obtain ⟨u,hu⟩ := not_forall.mp e
  obtain ⟨hu,lo⟩ := Classical.not_imp.mp hu
  obtain ⟨R,rfl⟩ := extract hu
  by_cases hh : ∀ v ∈ R, a.t < v
  · exact lone_budget h (lt_of_not_ge lo) hh nex m
  obtain ⟨v,hv⟩ := not_forall.mp hh
  obtain ⟨hv,hi⟩ := Classical.not_imp.mp hv
  obtain ⟨L,rfl⟩ := extract hv
  exact m.le.trans (paired_budget _ h (lt_of_not_ge lo) (le_of_not_gt hi))

end WorstFit
end

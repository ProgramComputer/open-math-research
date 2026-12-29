import Loads

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

def block : List ℝ := [8/16,1/16,8/16,1/16,2/16,7/16,5/16]

theorem block_size : ∀ x ∈ block, 0 < x ∧ x ≤ 1/2 := by
  simp only [block,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  norm_num

theorem noFit (h : All t B) (k : 1 < t+x) : ∀ u ∈ B, 1 < u+x := by
  intro u hu
  linarith [h u hu]

theorem blockWF (h : All 1 W) : Packs true block W (1 ::ₘ 1 ::ₘ W) := by
  unfold block
  refine .cons (.start _ (noFit h (by norm_num))) ?_
  refine .cons (.add _ _ (by norm_num) (fun _ => h.down (by norm_num))) ?_
  rw [show (8:ℝ)/16+1/16 = 9/16 by norm_num]
  refine .cons (.start _ (noFit (t:=9/16) (all_cons.mpr ⟨le_rfl,h.down (by norm_num)⟩)
    (by norm_num))) ?_
  refine .cons (.add _ _ (by norm_num) (fun _ =>
    all_cons.mpr ⟨by norm_num,h.down (by norm_num)⟩)) ?_
  rw [show (8:ℝ)/16+1/16 = 9/16 by norm_num]
  refine .cons (.add _ _ (by norm_num) (fun _ =>
    all_cons.mpr ⟨le_rfl,h.down (by norm_num)⟩)) ?_
  rw [show (9:ℝ)/16+2/16 = 11/16 by norm_num,cons_swap (11/16 : ℝ)]
  refine .cons (.add _ _ (by norm_num) (fun _ =>
    all_cons.mpr ⟨by norm_num,h.down (by norm_num)⟩)) ?_
  rw [show (9:ℝ)/16+7/16 = 1 by norm_num,cons_swap (1:ℝ) (11/16)]
  refine .cons (.add _ _ (by norm_num) (fun _ =>
    all_cons.mpr ⟨by norm_num,h.down (by norm_num)⟩)) ?_
  rw [show (11:ℝ)/16+5/16 = 1 by norm_num]
  exact .nil _

theorem blockC (h : All (10/16) C) :
    Packs false block C (12/16 ::ₘ 10/16 ::ₘ 10/16 ::ₘ C) := by
  unfold block
  refine .cons (.start _ (noFit h (by norm_num))) ?_
  refine .cons (.add _ _ (by norm_num) (by simp)) ?_
  rw [show (8:ℝ)/16+1/16 = 9/16 by norm_num]
  refine .cons (.start _ (noFit (t:=9/16) (all_cons.mpr ⟨le_rfl,h.down (by norm_num)⟩)
    (by norm_num))) ?_
  rw [cons_swap (8/16 : ℝ)]
  refine .cons (.add _ _ (by norm_num) (by simp)) ?_
  rw [show (9:ℝ)/16+1/16 = 10/16 by norm_num,cons_swap (10/16 : ℝ) (8/16)]
  refine .cons (.add _ _ (by norm_num) (by simp)) ?_
  rw [show (8:ℝ)/16+2/16 = 10/16 by norm_num]
  refine .cons (.start _ (noFit (t:=10/16)
    (all_cons.mpr ⟨le_rfl,all_cons.mpr ⟨le_rfl,h⟩⟩) (by norm_num))) ?_
  refine .cons (.add _ _ (by norm_num) (by simp)) ?_
  rw [show (7:ℝ)/16+5/16 = 12/16 by norm_num]
  exact .nil _

end WorstFit
end

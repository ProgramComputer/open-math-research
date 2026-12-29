import Upper
import Block

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

theorem Packs.append {f : Bool} {xs ys : List ℝ} (p : Packs f xs B C) (q : Packs f ys C W) :
    Packs f (xs ++ ys) B W := by
  induction p with
  | nil => exact q
  | cons m _ ih => exact .cons m (ih q)

theorem family (n : ℕ) :
    ∃ (xs : List ℝ) (W C : Bins), (∀ x ∈ xs, 0 < x ∧ x ≤ 1/2) ∧
      Packs true xs 0 W ∧ Packs false xs 0 C ∧
      All 1 W ∧ All (10/16) C ∧ W.card = 2*n ∧ C.card = 3*n := by
  induction n with
  | zero => exact ⟨[],0,0,by simp,.nil _,.nil _,all_zero,all_zero,by simp⟩
  | succ n ih =>
    obtain ⟨xs,W,C,h,m,j,hw,hc,cw,cc⟩ := ih
    refine ⟨xs ++ block,_,_,?_,m.append (blockWF hw),j.append (blockC hc),
      ?_,?_,?_,?_⟩
    · intro v hv
      exact (List.mem_append.mp hv).elim (h v) (block_size v)
    · simp [hw]
    · simp only [all_cons]
      exact ⟨by norm_num,le_rfl,le_rfl,hc⟩
    · simp only [card_cons,cw]; omega
    simp only [card_cons,cc]; omega

theorem resolution : Claim := by
  refine ⟨upper,?_⟩
  intro c b hc
  have p : 0 < 3-2*c := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (b/(3-2*c))
  obtain ⟨xs,W,C,h,m,j,_,_,cw,cc⟩ := family n
  refine ⟨xs,W,C,h,m,j,?_⟩
  rw [cw,cc]
  push_cast
  linarith [(div_lt_iff₀ p).mp hn]

end WorstFit
end

#print axioms WorstFit.resolution

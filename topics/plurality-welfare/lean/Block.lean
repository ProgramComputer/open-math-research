import Counts

noncomputable section
namespace Vote
variable {n m : ℕ}

/-- Each private alternative comes first on its own ballot and in the
bottom block elsewhere. The first common alternative always comes second. -/
def blockRank (i : Fin n) (x : Fin m) : ℕ :=
  if x.val = i.val then 1 else
  if n ≤ x.val then x.val-n+2 else
  if x.val < i.val then m-n+2+x.val else m-n+1+x.val

def block (h : n < m) : Profile n m where
  rank := blockRank
  valid := by
    intro i x
    unfold blockRank
    split_ifs <;> omega
  once := by
    intro i j hj hjm
    have ex : ∃ x : Fin m, blockRank i x = j := by
      by_cases e : j = 1
      · exact ⟨⟨i.val, by omega⟩, by simp [blockRank,e]⟩
      by_cases a : j ≤ m-n+1
      · exact ⟨⟨n+j-2, by omega⟩, by unfold blockRank; dsimp; split_ifs <;> omega⟩
      by_cases b : j < m-n+2+i.val
      · exact ⟨⟨j-(m-n+2), by omega⟩, by unfold blockRank; dsimp; split_ifs <;> omega⟩
      exact ⟨⟨j-(m-n+1), by omega⟩, by unfold blockRank; dsimp; split_ifs <;> omega⟩
    obtain ⟨x,hx⟩ := ex
    refine ⟨x,hx,?_⟩
    intro y hy
    apply Fin.ext
    unfold blockRank at hx hy
    split_ifs at hx hy <;> omega
end Vote
end

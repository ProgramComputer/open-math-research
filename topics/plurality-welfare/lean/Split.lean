import ThreeScore
import Rare

noncomputable section
namespace Vote

def splitRank (i : Fin 9) (x : Fin 3) : ℕ :=
  if i.val < 4 then x.val + 1
  else if i.val < 7 then (if x.val = 0 then 3 else x.val)
  else 3 - x.val

def splitProfile : Nine where
  rank := splitRank
  valid := by intro i x; unfold splitRank; split_ifs <;> omega
  once := by
    intro i j h g
    have e : ∀ i : Fin 9, ∀ j : Fin 3, ∃ x : Fin 3,
        splitRank i x = j.val+1 ∧ ∀ y : Fin 3, splitRank i y = j.val+1 → y = x := by
      decide +kernel
    obtain ⟨x,a,b⟩ := e i ⟨j-1, by omega⟩
    dsimp at a b
    rw [Nat.sub_add_cancel h] at a b
    exact ⟨x,a,b⟩

theorem tally : top splitProfile 0 = 4 ∧ top splitProfile 1 = 3 ∧
    top splitProfile 2 = 2 ∧ pair splitProfile 0 = 4 ∧ pair splitProfile 1 = 9 := by
  decide +kernel

theorem fail_zero : ¬ safe splitProfile 0 (3/4) := by
  intro f
  have e := f (coin (3/5) (by norm_num) (by norm_num)) 1
  obtain ⟨t0,t1,_,b0,b1⟩ := tally
  rw [coin_score,coin_score,response,response,t0,t1,b0,b1] at e
  norm_num [curve] at e

theorem split_case : (∀ x, plurality splitProfile x → ¬safe splitProfile x (3/4)) ∧
    ∀ c : ℝ, 3/4 < c → ∀ x, ¬safe splitProfile x c := by
  obtain ⟨t0,t1,t2,_,_⟩ := tally
  constructor
  · intro x h
    have e := h 0
    rcases cases3 x with rfl|rfl|rfl
    · exact fail_zero
    · omega
    · omega
  intro c hc x h
  have e := necessary (by linarith : 0 ≤ c) h 0
  rcases cases3 x with rfl|rfl|rfl
  · apply fail_zero
    intro D y
    have w := le_csSup (rounded_bdd splitProfile y D) (Set.mem_range_self 0)
    have b : 0 ≤ welfare splitProfile y D := by simpa [rounded,welfare] using w
    exact (mul_le_mul_of_nonneg_right hc.le b).trans (h D y)
  · rw [t0,t1] at e; norm_num at e; linarith
  · rw [t0,t2] at e; norm_num at e; linarith

end Vote
end

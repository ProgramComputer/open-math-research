import FullLayer

noncomputable section
namespace CellAverage
open Finset

variable {k n : ℕ} {p q b : Poly} {x y : ℕ → ℝ}

theorem shiftTop_linear (d : Degree k p) (v : ℕ → ℝ) {i : ℕ} (hi : k+i ≤ 2*n) :
    shiftTop p k i v =
      ∑ j ∈ range (2*n+1), v j * shiftTop p k i (entry j) := by
  induction d with
  | zero => simp [shiftTop]
  | step a b c h _ ih =>
    unfold shiftTop at ih ⊢
    simp only [mul_add,sum_add_distrib,← ih]
    congr 1
    by_cases eq : a+b=k
    · have e : a+i ∈ range (2*n+1) := mem_range.mpr (by omega)
      rw [sum_eq_single_of_mem (a+i) e]
      · simp [scan,eq,entry,mul_comm]
      · intro j _ ne
        simp [scan,eq,entry,Ne.symm ne]
    · simp [scan,eq]

theorem simple_rank : RankTest := by
  intro n q b x y d a eq z hz
  classical
  by_contra nz
  have lt : ((positions n).erase z).card < (range (2*n+1)).card := by
    have h := card_erase_lt_of_mem hz
    rw [card_range]
    have : (positions n).card = 2*n+1 := by
      rw [positions,card_disjSum,card_range,card_range];omega
    exact h.trans_eq this
  let A (i : ℕ) (j : ℕ ⊕ ℕ) := topRows q b n j (entry i)
  obtain ⟨v,⟨i,hi,ne⟩,h⟩ := null_vector _ _ A lt
  have vanish (j) (hj : j ∈ positions n) (e : j ≠ z) : topRows q b n j v = 0 := by
    have t := h j (mem_erase.mpr ⟨e,hj⟩)
    rcases mem_disjSum.mp hj with ⟨m,hm,rfl⟩|⟨m,hm,rfl⟩
    · have := mem_range.mp hm
      exact (shiftTop_linear (n:=n) d.degreeQ v (i:=m) (by omega)).trans t
    have := mem_range.mp hm
    exact (shiftTop_linear (n:=n) d.degreeB v (i:=m) (by omega)).trans t
  apply ne
  apply d.top_kernel v _ i (mem_range.mp hi)
  intro j hj
  by_cases e : j = z
  · subst j
    have t := eq v
    rw [sum_eq_single_of_mem z hz] at t
    · exact (mul_eq_zero.mp t).resolve_left nz
    · intro j h ne
      rw [vanish j h ne,mul_zero]
  exact vanish j hj e

#print axioms simple_rank
end CellAverage

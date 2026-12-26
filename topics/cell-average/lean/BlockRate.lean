import BlockProject
import MaxCompact
import DerTrial

noncomputable section
namespace CellAverage

variable {n : ℕ} {u a : ℝ} {q : Poly}

theorem block_trial (n : ℕ) (lo : 0 < u) (_hi : u ≤ 1) :
    ∃ c ∈ ratios u (blockSquares n), c ≤ 1/2 := by
  let p := rowXPoly (legD n)
  have h : 1 ≤ capacity n := by
    unfold capacity
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have h' : 0 < capacity n := zero_lt_one.trans_le h
  have e : 2 * area (square p) ≤ boundary u (square p) := by
    unfold p boundary
    rw [trial_area,trial_edgeX,trial_edgeY]
    have v := mul_le_mul_of_nonneg_left h h'.le
    linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ 1+u by linarith only [lo])]
  have y : 0 < area (square p) := (trial_area n).symm ▸ h'
  have b : 0 < boundary u (square p) := lt_of_lt_of_le (by positivity) e
  refine ⟨_,⟨_,⟨p,(der_degree n).rowX,trial_block n,rfl⟩,b.ne',rfl⟩,?_⟩
  exact (div_le_iff₀ b).mpr (by linarith only [e])

theorem block_set_lower (lo : 0 < u) (hi : u ≤ 1)
    (c : ℝ) (h : c ∈ ratios u (blockSquares n)) : 0 ≤ c := by
  rcases h with ⟨_,⟨p,d,_,rfl⟩,_,rfl⟩
  exact div_nonneg (area_nonneg d.half_twice.positiveSquare) (d.trace_lower lo hi)

theorem block_bdd (n : ℕ) (lo : 0 < u) (hi : u ≤ 1) :
    BddBelow (ratios u (blockSquares n)) := ⟨0,fun _ h => block_set_lower lo hi _ h⟩

theorem block_nonempty (n : ℕ) (lo : 0 < u) (hi : u ≤ 1) :
    (ratios u (blockSquares n)).Nonempty := by
  obtain ⟨c,h,_⟩ := block_trial n lo hi
  exact ⟨c,h⟩

theorem blockRate_lower (n : ℕ) (lo : 0 < u) (hi : u ≤ 1) : 0 ≤ blockRate n u :=
  le_csInf (block_nonempty n lo hi) (block_set_lower lo hi)

theorem blockRate_upper (n : ℕ) (lo : 0 < u) (hi : u ≤ 1) : blockRate n u ≤ 1/2 := by
  obtain ⟨_,h,e⟩ := block_trial n lo hi
  exact le_trans (csInf_le (block_bdd n lo hi) h) e

theorem blockRate_psd (lo : 0 < u) (hi : u ≤ 1) (p : Poly) (d : Degree n p) (h : Block n p) :
    0 ≤ residual u (blockRate n u) (square p) := by
  unfold residual
  rcases (d.trace_lower lo hi).eq_or_lt with e|b
  · rw [← e,mul_zero,sub_zero]
    exact area_nonneg d.half_twice.positiveSquare
  apply sub_nonneg.mpr
  apply (le_div_iff₀ b).mp
  exact csInf_le (block_bdd n lo hi) ⟨_,⟨p,d,h,rfl⟩,b.ne',rfl⟩

theorem unit_from_block (h : a ∈ ratios u (blockSquares n)) :
    ∃ A, UnitTable n A ∧ Block n (build n A) ∧ residual u a (square (build n A)) = 0 := by
  rcases h with ⟨_,⟨p,d,g,rfl⟩,ne,rfl⟩
  have np : p ≠ 0 := by
    intro z
    apply ne
    rw [z]
    simp [square,boundary,edgeX,edgeY]
  obtain ⟨A,c,t,e⟩ := d.unit_table np
  refine ⟨A,t,?_⟩
  rw [e]
  exact ⟨g.scale c,rescale_zero d (by rw [residual,div_mul_cancel₀ _ ne,sub_self]) c⟩

end CellAverage

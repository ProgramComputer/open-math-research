import BlockPathTest
import BlockAlong
import MaxOnlyX

noncomputable section
namespace CellAverage
variable {n : ℕ} {q : Poly}

theorem block_corner (hn : 0 < n) : BlockCorner n := by
  intro u lo hi q h
  rcases hi.eq_or_lt with rfl|lt
  · exact (via_block_end n hn q h).1
  exact h.corner_inside hn lo lt

theorem block_rate_one (hn : 0 < n) : blockRate n 1 * 2 * capacity n = 1 := by
  let a := 1/(2 * capacity n)
  have hc := capacity_pos n
  have pos : 0 < a := by unfold a; positivity
  have e : a * 2 * capacity n = 1 := by
    unfold a
    field_simp
  have ne : rowXPoly (legD n) ≠ 0 := by
    intro z
    have h := trial_area n
    rw [z] at h
    exact hc.ne h
  have z : residual 1 a (square (rowXPoly (legD n))) = 0 := by
    rw [residual,boundary,trial_area,trial_edgeX,trial_edgeY]
    linarith only [congrArg (· * capacity n) e]
  have eq : a = blockRate n 1 := block_rate_characterized zero_lt_one le_rfl
    (der_degree n).rowX (trial_block n) ne z
    (fun p d _ => side_psd hn pos.le (by linarith only [e]) p d)
  rw [← eq,e]

theorem BlockRoot.at_one (hn : 0 < n) (h : BlockRoot n 1 q) (norm : val q 1 1 = 1) :
    q = rowXPoly (fun w => (1/capacity n)*legD n w) := by
  have z : residual 1 (blockRate n 1) (square (rowXPoly (legD n))) = 0 := by
    rw [residual,boundary,trial_area,trial_edgeX,trial_edgeY]
    linarith only [congrArg (· * capacity n) (block_rate_one hn)]
  have c : val (rowXPoly (legD n)) 1 1 = capacity n := by
    rw [rowX_val]
    simpa only [rowVal,legD,one_pow,mul_one] using leg_derivative n
  funext w
  have p := (block_corner hn).proportional zero_lt_one le_rfl h norm
    (der_degree n).rowX (trial_block n) z w
  rw [c] at p
  change q w = 1 / capacity n * rowXPoly (legD n) w
  rw [p,← mul_assoc,div_mul_cancel₀ _ (capacity_pos n).ne',one_mul]

theorem via_block_path : BlockPathTest := by
  intro n hn
  obtain ⟨Q,hQ,lim⟩ := via_block_corner n (block_corner hn)
  obtain ⟨b,c,_⟩ := hQ 1 zero_lt_one le_rfl
  refine ⟨block_rate_one hn,blockRate_along n,Q,b.at_one hn c,?_,lim⟩
  intro u lo hi
  obtain ⟨h,v,prop⟩ := hQ u lo hi
  refine ⟨blockRate_positive n lo hi,h,v,?_⟩
  intro p hp np
  funext w
  rw [prop p hp.degree hp.block hp.zero w,np,one_mul]

end CellAverage

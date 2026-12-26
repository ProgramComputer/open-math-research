import BlockAttain
import ProductStrict
import Scaled

/-! Trial bounds and the identity that splits the residual into a
product of the tilted forms and the corner term. -/
noncomputable section
namespace CellAverage

variable {n : ℕ} {p q : Poly} {u a : ℝ}

theorem trial_bound (n : ℕ)
    (h : 0 ≤ residual u a (square (rowXPoly (legD n)))) :
    (1+u)*a*capacity n + (1-u)*a ≤ 1 := by
  rw [residual,boundary,trial_area,trial_edgeX,trial_edgeY] at h
  apply le_of_mul_le_mul_right _ (capacity_pos n)
  linarith only [h]

theorem block_bound (n : ℕ) (lo : 0 < u) (hi : u ≤ 1) :
    (1+u)*blockRate n u*capacity n + (1-u)*blockRate n u ≤ 1 :=
  trial_bound n (blockRate_psd lo hi _ (der_degree n).rowX (trial_block n))

theorem block_strict (n : ℕ) (lo : 0 < u) (hi : u < 1) :
    (1+u)*blockRate n u*capacity n < 1 ∧ (1-u)*blockRate n u*capacity n < 1 := by
  have a := blockRate_positive n lo hi.le
  have e := block_bound n lo hi.le
  have c := capacity_pos n
  have b : (1+u)*blockRate n u*capacity n < 1 := by
    linarith only [e,mul_pos (sub_pos.mpr hi) a]
  exact ⟨b,(mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (show 1-u < 1+u by linarith only [lo]) a) c).trans b⟩

theorem scaled_product_pos (hn : 0 < n) {c d : ℝ}
    (lc : c * capacity n < 1) (ld : d * capacity n < 1)
    (dp : Degree n p) (ne : p ≠ 0) :
    0 < square p (fun i j => scaledMoment c i * scaledMoment d j) :=
  via_product_pos n _ _ (fun _ => scaled_pos hn lc) (fun _ => scaled_pos hn ld) p dp ne

theorem product_corner (d : Degree n p) (u a : ℝ) :
    p (fun i j => scaledMoment ((1+u)*a) i * scaledMoment ((1-u)*a) j) =
      residual u a p + ((1+u)*a)*((1-u)*a) * p (fun i j => endPt i * endPt j) := by
  rw [d.residual,← d.scale,← d.add]
  congr 1
  funext i j
  unfold scaledMoment mono
  ring

theorem Block.corner_square (b : Block n p) (d : Degree n p) :
    square p (fun i j => endPt i * endPt j) = (val p 1 1)^2 := by
  have e : square p (fun i j => endPt i * endPt j) =
      val (square p) 1 1 := by
    unfold val square
    apply b.congr d
    intro i j i' j'
    apply b.congr d
    intro r s r' s'
    have a : (i+r)%2 = 0 := by omega
    have c : (j+s)%2 = 0 := by omega
    simp [endPt,a,c]
  exact e.trans (d.evalSquare 1 1)

theorem BlockRoot.corner_inside (hn : 0 < n) (lo : 0 < u) (hi : u < 1)
    (h : BlockRoot n u q) : val q 1 1 ≠ 0 := by
  obtain ⟨l,r⟩ := block_strict n lo hi
  have g := scaled_product_pos hn l r h.degree h.nonzero
  rw [product_corner h.degree.half_twice.sq,h.zero,h.block.corner_square h.degree] at g
  intro z
  simp [z] at g

end CellAverage

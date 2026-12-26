import BlockBound
import Reproduce

/-!
For a normalized optimizer, stationarity converts every product
moment into a corner term. Only the matching parity survives.
-/
noncomputable section
namespace CellAverage

variable {n i j : ℕ} {q p : Poly} {u c d : ℝ}

theorem Block.edge_moment (h : Block n q) (dq : Degree n q)
    (one : val q 1 1 = 1) (i j : ℕ) :
    q (edgeTable i j) = endPt (n+i) * endPt j := by
  have e : q (fun _ _ => 1) = 1 := by simpa only [val,one_pow,one_mul] using one
  have t := dq.scale (endPt (n+i) * endPt j) (fun _ _ => 1)
  rw [e,mul_one] at t
  refine Eq.trans (h.congr dq ?_) t
  intro r s a b
  unfold edgeTable
  rw [end_move r n i a,end_move s 0 j b,zero_add]

theorem BlockRoot.tilted_moment (h : BlockRoot n u q) (one : val q 1 1 = 1)
    (ij : i+j ≤ n) :
    let c := (1+u)*blockRate n u
    let d := (1-u)*blockRate n u
    q (tiltedTable c d i j) = c*d*(endPt (n+i)*endPt j) := by
  have m : Degree n (fun w => w i j) := by
    simpa only [one_mul,add_zero] using Degree.step i j 1 ij Degree.zero
  have e := product_corner (h.degree.product m) u (blockRate n u)
  rw [h.annQ _ m,zero_add] at e
  dsimp only
  rw [← h.block.edge_moment h.degree one]
  exact e

/-- All the tilted moments through degree n determine a polynomial
of that degree, by strict positivity on its square. -/
theorem tilted_zero_row (hn : 0 < n) (hc : c*capacity n < 1) (hd : d*capacity n < 1)
    (dp : Degree n p) (h : ∀ i j, i+j ≤ n → p (tiltedTable c d i j) = 0) : p = 0 := by
  by_contra ne
  apply (scaled_product_pos hn hc hd dp ne).ne'
  unfold square
  apply dp.vanish
  intro i j ij
  simp only [Nat.add_comm i,Nat.add_comm j]
  exact h i j ij

end CellAverage

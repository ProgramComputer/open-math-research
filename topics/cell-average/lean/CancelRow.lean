import EdgeKernel
import CellRule

noncomputable section
namespace CellAverage

variable {n k : ℕ} {p q : Poly} {c d e : ℝ}

theorem cancel_aux (hp : Degree k p) (u a : ℝ) (hq : Degree n q)
    (h : ∀ i j, i+j ≤ n →
      p (tiltedTable ((1+u)*a) ((1-u)*a) i j) =
        ((1+u)*a)*((1-u)*a) * p (edgeTable i j)) :
    residual u a (product p q) = 0 := by
  rw [(hp.product hq).residual]
  unfold product
  induction hq with
  | zero => exact hp.vanish _ (fun _ _ _ => rfl)
  | step i j z ij _ ih =>
    have e (r s) : mono u a (r+i) (s+j) =
        tiltedTable ((1+u)*a) ((1-u)*a) i j r s -
        ((1+u)*a)*((1-u)*a) * edgeTable i j r s := by
      unfold mono tiltedTable tiltShift scaledMoment edgeTable
      ring
    have m : p (fun r s => mono u a (r+i) (s+j)) = 0 := by
      have diff (w v : Table) : p (fun i j => w i j - v i j) = p w - p v := by
        rw [show (fun i j => w i j - v i j) = (fun i j => w i j + (-1)*v i j)
            by funext i j; ring,hp.add,hp.scale]
        ring
      simp_rw [e]
      rw [diff,hp.scale,h i j ij,sub_self]
    dsimp only
    rw [hp.add,hp.scale,m,ih,mul_zero,add_zero]

theorem tensor_orth (c d : ℝ) (i j r s : ℕ) (lt : i+j < r+s) :
    tensorRow (tilted r c) (tilted s d) (tiltedTable c d i j) = 0 := by
  have e := tensor_value (tilted_degree r c).row (tilted_degree s d).row
    (tiltShift c i) (tiltShift d j)
  refine e.trans ?_
  by_cases h : i < r
  · exact mul_eq_zero_of_left ((legendre_tilted _ _).2.2 _ h) _
  exact mul_eq_zero_of_right _ ((legendre_tilted _ _).2.2 _ (by omega : j < s))

theorem tensor_ends (c d : ℝ) (i j r s : ℕ) :
    tensorRow (tilted r c) (tilted s d) (edgeTable i j) = endPt (r+i)*endPt (s+j) := by
  refine (tensor_value (tilted_degree r c).row (tilted_degree s d).row
    (fun x => endPt (x+i)) (fun y => endPt (y+j))).trans ?_
  rw [tilted_endpoint,tilted_endpoint]

theorem tilted_one (h : ℝ) : tilted 1 h = rowVar := by
  funext w
  unfold tilted legD capacity rowVar
  norm_num [legendre,raiseTerm]
  ring

end CellAverage

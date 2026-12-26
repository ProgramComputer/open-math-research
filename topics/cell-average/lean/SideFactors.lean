import SidePole

/-!
The gaps between capacities factor as a difference of indices
times their shifted sum. The factor j+1 cancels before substituting
the parity of n. This also covers the final odd weight.
-/
noncomputable section
namespace CellAverage

theorem sideWeight_factored {n j : ℕ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (pc : c*capacity n < 1) (pd : d*capacity n < 1) (hj : 0 < j) (lt : 2*j < n) :
    sideWeight n c d j ≤
      capacity n * (2*((n:ℝ)-2*j)+1) * (2*(j:ℝ)+1) /
        ((((n:ℝ)-2*j)*((n:ℝ)+2*j+3)/2)*j*((2*(n:ℝ)-2*j+2)^2-1)) := by
  have a : capacity (2*j) = (2*(j:ℝ)+1)*(j+1) := by
    unfold capacity
    push_cast
    ring
  have y : capacity n-capacity (2*j) = ((n:ℝ)-2*j)*((n:ℝ)+2*j+3)/2 := by
    unfold capacity
    push_cast
    ring
  have x : capacity n-capacity (n-2*j) = (j:ℝ)*(2*n-2*j+3) := by
    unfold capacity
    rw [Nat.cast_sub lt.le]
    push_cast
    ring
  have z : capacity n-sidePrev n j = ((j:ℝ)+1)*(2*n-2*j+1) := by
    rw [sidePrev_cast lt.le,capacity]
    ring
  apply (sideWeight_bound hc hd pc pd hj lt).trans_eq
  rw [sidePrev_gap lt.le,x,y,z,a]
  have cancel : (j:ℝ)+1 ≠ 0 := by positivity
  rw [← mul_div_mul_right (capacity n * (2*((n:ℝ)-2*j)+1) * (2*(j:ℝ)+1)) _ cancel]
  congr 1 <;> ring

end CellAverage

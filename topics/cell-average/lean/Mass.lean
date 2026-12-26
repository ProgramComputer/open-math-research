import Coefficients
noncomputable section
namespace CellAverage
open Finset

def mass (n : ℕ) (A : Table) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i), |A i j|

variable {n : ℕ} {A : Table}

theorem entry_le_mass (i j : ℕ) (h : i+j ≤ n) :
    |A i j| ≤ mass n A := by
  have hi : i ∈ range (n+1) := mem_range.mpr (by omega)
  have hj : j ∈ range (n+1-i) := mem_range.mpr (by omega)
  unfold mass
  apply le_trans (single_le_sum (f:=fun j => |A i j|) (fun _ _ => abs_nonneg _) hj)
  exact single_le_sum (f := fun i => ∑ j ∈ range (n+1-i), |A i j|)
    (fun i _ => sum_nonneg (fun _ _ => abs_nonneg _)) hi

theorem mass_zero (h : ∀ i j, i+j ≤ n → A i j = 0) : mass n A = 0 := by
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have := mem_range.mp hj
  rw [h i j (by omega),abs_zero]

theorem mass_pos {p : Poly} (hp : Degree n p) (h : val p 1 1 = 1) :
    0 < mass n (coeff p) := by
  by_contra! e
  have h' (i j : ℕ) (d : i+j ≤ n) : coeff p i j = 0 :=
    abs_nonpos_iff.mp ((entry_le_mass i j d).trans e)
  have t : val p 1 1 = 0 := by
    unfold val
    rw [← hp.expand]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    rw [h' i j (by omega),zero_mul]
  exact one_ne_zero (h.symm.trans t)

theorem area_pos (h : mass n A = 1) :
    0 < area (square (build n A)) := by
  have d := build_degree n A
  have e : Degree ((2*n)/2) (build n A) := d.mono (by omega)
  apply (area_nonneg e.positiveSquare).lt_of_ne
  intro z
  have b (i j : ℕ) (v : i+j ≤ n) : A i j = 0 := by
    rw [← build_coeff A i j v]
    exact d.of_area_zero z.symm (entry i) (entry j)
  exact one_ne_zero (h.symm.trans (mass_zero b))

end CellAverage

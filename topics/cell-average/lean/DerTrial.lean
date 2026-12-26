import Tilted
import RowCardinal

noncomputable section
namespace CellAverage

def endpointRow (n : ℕ) (f : RowFn) := f (fun i => endPt (n+i))

theorem Row.inner_symm {f g : RowFn} (a : Row f) (b : Row g) (μ : ℕ → ℝ) :
    rowMul f g μ = rowMul g f μ := by
  unfold rowMul
  rw [a.swap_apply b (fun i j => μ (i+j))]
  simp only [Nat.add_comm]

theorem pair_der {n m : ℕ} {f : RowFn} (d : RowDegree m f) (h : m ≤ n+1) :
    rowMul f (legD n) moment = endpointRow n f := by
  apply d.same_on
  intro i hi
  simpa only [Nat.add_comm] using derivative_rep n i (hi.trans h)

theorem endpoint_der (n i : ℕ) :
    endpointRow i (legD n) = endPt (n+i)*capacity n := by
  simpa only [endpointRow, Nat.add_comm] using der_endpoint n i

theorem trial_block (n i j : ℕ) (h : i%2 ≠ n%2 ∨ j%2 ≠ 0) :
    coeff (rowXPoly (legD n)) i j = 0 := by
  unfold coeff rowXPoly legD
  refine Eq.trans (leg_parity _ _ (fun _ => 0) ?_) (leg_degree _).row.zeros
  intro k e
  by_cases hk : k = 0
  · simp [hk]
  simp only [entry]
  split_ifs <;> first | omega | ring

theorem trial_area (n : ℕ) :
    area (square (rowXPoly (legD n))) = capacity n := by
  have e : square (rowXPoly (legD n)) = rowXPoly (rowMul (legD n) (legD n)) := rfl
  rw [e,rowX_area,pair_der (der_degree n) (le_of_lt (Nat.lt_succ_self _)),endpoint_der]
  have a : (n+n)%2 = 0 := by omega
  simp [endPt,a]

theorem trial_edgeX (n : ℕ) :
    edgeX (square (rowXPoly (legD n))) = capacity n ^ 2 := by
  have e (i : ℕ) : legD n (fun j => endPt (i+j)) = capacity n * endPt (i+n) := by
    rw [← show endpointRow i (legD n) = legD n (fun j => endPt (i+j)) from rfl,
      endpoint_der, Nat.add_comm n, mul_comm]
  have z : moment 0 = 1 := by norm_num [moment,endPt]
  simp only [edgeX,square,rowXPoly,Nat.zero_add,z,mul_one,e]
  rw [(der_degree _).row.scale,der_endpoint]
  simp [endPt,show (n+n)%2 = 0 by omega,pow_two]

theorem trial_edgeY (n : ℕ) :
    edgeY (square (rowXPoly (legD n))) = capacity n := by
  have z : moment 0 = 1 := by norm_num [moment,endPt]
  simpa only [area,square,edgeY,rowXPoly,Nat.zero_add,z,show endPt 0 = 1 by rfl]
    using trial_area n

end CellAverage

import OddSideTest
import LegParity

/-! On each horizontal side, the two terms in oddAux have even parity
in y. For the second term this uses the shift by one in the y index. -/
noncomputable section
namespace CellAverage

private theorem at_even_power {k : ℕ} {y : ℝ} (e : k%2 = 0) (hy : |y| = 1) :
    y^k = 1 := by
  rw [← (Nat.even_iff.mpr e).pow_abs,hy,one_pow]

theorem tilted_even_edge {k : ℕ} (he : k%2 = 0) (d : ℝ) {y : ℝ} (hy : |y| = 1) :
    tilted k d (fun i => y^i) = 1 := by
  have a : legendre k (fun i => y^i) = legendre k (fun _ => 1) :=
    leg_parity _ _ _ (fun i h => at_even_power (h.trans he) hy)
  have b : legD k (fun i => y^i) = capacity k := by
    rw [legD,← leg_derivative]
    apply leg_parity
    intro i hi
    rw [at_even_power (show (i-1)%2 = 0 by omega) hy,mul_one]
  rw [tilted,a,leg_normalized,b]
  ring

private theorem tensor_shift_edge {k : ℕ} (he : k%2 = 1) (l : ℕ) (c d x : ℝ)
    {y : ℝ} (hy : |y| = 1) :
    tensorRow (endKernel l c) (endKernel k d) (fun i j => x^i*y^(j+1)) =
      tensorRow (endKernel l c) (endKernel k d) (fun i _ => x^i) := by
  unfold tensorRow
  apply congrArg (endKernel l c)
  funext i
  unfold endKernel legD
  apply congrArg (1 / (1-d*capacity k) * ·)
  apply leg_parity
  intro j hj
  by_cases h : j = 0
  · simp [h]
  dsimp only
  rw [at_even_power (show (j-1+1)%2 = 0 by omega) hy,mul_one]

theorem rows_shift_edge {n m : ℕ} (odd : n%2 = 1) (hm : 2*m ≤ n)
    (c d x : ℝ) {y : ℝ} (hy : |y| = 1) :
    rowsTo n c d m (fun i j => x^i*y^(j+1)) = rowsTo n c d m (fun i _ => x^i) := by
  induction m with
  | zero => exact tensor_shift_edge odd 0 c d x hy
  | succ m ih =>
    have h : (n-2*(m+1))%2 = 1 := by omega
    simp only [rowsTo,ih (by omega),tensor_shift_edge h _ c d x hy]

theorem odd_edge {n : ℕ} (odd : n%2 = 1) (c d x : ℝ) {y : ℝ} (hy : |y| = 1) :
    val (oddAux n c d) x y = 1-c*d*val (cornerKernel n c d) 1 1 +
      c*d*val (cornerKernel n c d) x 1 := by
  simp only [val,oddAux,rowYPoly,pow_zero,one_mul,one_pow,mul_one]
  rw [tilted_even_edge (show (n+1)%2 = 0 by omega) _ hy,mul_one,
    cornerKernel,rows_shift_edge odd (by omega) c d x hy]

end CellAverage

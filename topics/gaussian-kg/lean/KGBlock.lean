import KGDynamics

/-! Lower bound obtained by sampling for k consecutive stages, then stopping
or playing for all t remaining stages according to the resulting posterior mean. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section
namespace Bonus

variable {g : ℝ} {n : ℕ}

lemma commit (h : Discount g) (t : ℕ) (hn : 0 < n) (x : ℝ) :
    A g t * max x 0 ≤ V g t n x := by
  induction t generalizing n x with
  | zero => simp [A,V]
  | succ t ih =>
    have hi := integral_mono ((affine_int (step n) x).const_mul (A g t))
      ((v_good h t (Nat.succ_pos n)).int (step n) x) (fun z =>
        (mul_le_mul_of_nonneg_left (le_max_left _ 0) (a_pos h t)).trans
          (ih (Nat.succ_pos n) (x+z)))
    rw [integral_const_mul, affine_mean] at hi
    change A g t * x ≤ P (step n) (V g t (n+1)) x at hi
    rw [mul_max_of_nonneg _ _ (a_pos h _), mul_zero, v_eq g t hn, a_next h]
    exact max_le_max (by linarith [mul_le_mul_of_nonneg_left hi h.pos.le]) le_rfl

def info (n : ℕ) : ℕ → ℝ≥0
  | 0 => 0
  | k+1 => step n + info (n+1) k

lemma info_eq (hn : 0 < n) (k : ℕ) :
    info n k + ((n+k : ℕ) : ℝ≥0)⁻¹ = (n : ℝ≥0)⁻¹ := by
  induction k generalizing n with
  | zero => simp [info]
  | succ k ih =>
    rw [info, add_assoc, show n + (k+1) = n+1+k by omega, ih (Nat.succ_pos n),
      variance_sum hn]

lemma block (h : Discount g) (k t : ℕ) (hn : 0 < n) (x : ℝ) :
    A g k*x + g^k*A g t*U (info n k) x ≤ V g (k+t) n x := by
  induction k generalizing n x with
  | zero => simpa [info,u_zero,A] using commit h t hn x
  | succ k ih =>
    let v := step n
    let w := info (n+1) k
    have h₁ := (affine_int v x).const_mul (A g k)
    have h₂ := ((good_U w).int v x).const_mul (g^k*A g t)
    have hi := integral_mono (h₁.add h₂) ((v_good h (k+t) (Nat.succ_pos n)).int v x)
      (fun z => ih (Nat.succ_pos n) (x+z))
    simp only [Pi.add_apply] at hi
    rw [integral_add h₁ h₂, integral_const_mul, affine_mean, integral_const_mul] at hi
    change A g k*x + g^k*A g t*P v (U w) x ≤ P v (V g (k+t) (n+1)) x at hi
    rw [combine] at hi
    rw [show k+1+t=k+t+1 by omega, v_eq g (k+t) hn, a_next h, pow_succ, info]
    apply le_max_of_le_left
    dsimp [v,w] at hi
    linarith only [mul_le_mul_of_nonneg_left hi h.pos.le]

end Bonus

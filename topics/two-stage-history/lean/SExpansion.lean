import SLaguerre
import SForms

/-!
# Two quadratic forms

For the polynomial with Laguerre coefficients c, orthogonality diagonalizes
the squared norm. Multiplication by Y in the same basis is tridiagonal.
Its quadratic form is a weighted sum of squared first differences.
-/

noncomputable section
namespace Threshold.Lag
open Polynomial Finset

def series (r : ℝ) (c : ℕ → ℝ) : ℕ → ℝ[X]
| 0 => 0
| i+1 => series r c i + C (c i) * L r i

lemma series_deg (r : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    (series r c (n+1)).natDegree ≤ n := by
  induction n with
  | zero => simp [series,L]
  | succ n ih =>
    rw [series]
    refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
    exact natDegree_C_mul_le _ _ |>.trans (L_deg r (n+1))

variable {r : ℝ}

lemma orth (hr : 0 < r) (c : ℕ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    M r (L r n * series r c j) = 0 := by
  induction j with
  | zero => simp [series]
  | succ j ih =>
    rw [series,mul_add (L r n),mul_left_comm (L r n) (C _),M_add,M_C,inner_lt hr n j hj,ih (by omega)]
    ring

lemma square_add (r a : ℝ) (q p f : ℝ[X]) :
    M r (q * (p + C a * f)^2) = M r (q * p^2) +
    2 * a * M r (q * f * p) + a^2 * M r (q * f * f) := by
  rw [show q * (p + C a * f)^2 = q * p^2 + C (2*a) * (q*f*p) + C (a^2) * (q*f*f)
        by simp only [map_mul,map_ofNat,map_pow]; ring,
    M_add,M_add,M_C,M_C]

lemma series_size (hr : 0 < r) (c : ℕ → ℝ) (n : ℕ) :
    M r ((series r c n)^2) = sizeForm n c := by
  induction n with
  | zero => simp [series,sizeForm]
  | succ n ih =>
    rw [series,← one_mul ((_ + _)^2),square_add,one_mul,one_mul,orth hr c n n le_rfl,
      inner_diag hr,ih,sizeForm,sizeForm,sum_range_succ]
    ring

lemma three_term (r : ℝ) (n : ℕ) :
    Y r * L r (n+1) = C (2*((n:ℝ)+2))*L r (n+1) -
      C ((n:ℝ)+2)*L r (n+2) - C ((n:ℝ)+2)*L r n := by
  have h := up_L r (n+1)
  rw [Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring] at h
  rw [← h, ← down_L,up,down]
  simp only [map_add,map_mul,map_ofNat,map_one]
  ring

lemma cross (hr : 0 < r) (c : ℕ → ℝ) (n : ℕ) :
    M r (Y r * L r (n+1) * series r c (n+1)) =
      - ((n:ℝ)+1) * (n+2) * c n := by
  rw [three_term,sub_mul,sub_mul,mul_assoc (C _),mul_assoc (C _),mul_assoc (C _),
    M_sub,M_sub,M_C,M_C,M_C,orth hr c _ _ le_rfl,orth hr c _ _ (by omega)]
  rw [series,mul_add (L r n),mul_left_comm (L r n) (C _),M_add,M_C,orth hr c _ _ le_rfl,inner_diag hr]
  ring

lemma diagonal (hr : 0 < r) (n : ℕ) :
    M r (Y r * L r n * L r n) = 2 * ((n:ℝ)+1)^2 := by
  cases n with
  | zero =>
    rw [mul_assoc,parts hr]
    simp [L,E]
  | succ n =>
    rw [three_term,sub_mul,sub_mul,mul_assoc (C _),mul_assoc (C _),mul_assoc (C _),
      M_sub,M_sub,M_C,M_C,M_C,inner_diag hr,inner_lt hr (n+2) (n+1) (by omega),
      mul_comm (L r n) (L r (n+1)),inner_lt hr _ _ (by omega),Nat.cast_succ]
    ring

lemma series_step_aux (hr : 0 < r) (c : ℕ → ℝ) (n : ℕ) :
    M r (Y r * series r c (n+1)^2) =
      stepForm n c + ((n:ℝ)+1)*(n+2)*(c n)^2 := by
  induction n with
  | zero =>
    rw [series,square_add,diagonal hr,series]
    simp [stepForm]
    ring
  | succ n ih =>
    rw [series,square_add,cross hr,diagonal hr,ih,stepForm,stepForm,sum_range_succ,Nat.cast_succ]
    ring

lemma series_step (hr : 0 < r) (c : ℕ → ℝ) (n : ℕ) (hz : c n = 0) :
    M r (Y r * series r c n ^ 2) = stepForm n c := by
  have h := series_step_aux hr c n
  rw [series,hz,map_zero,zero_mul,add_zero] at h
  simpa using h

end Threshold.Lag

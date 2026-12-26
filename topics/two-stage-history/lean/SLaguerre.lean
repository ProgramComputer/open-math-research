import SGamma

/-!
# A polynomial basis for testing the endpoints

Starting with 1, the raising operation produces Laguerre polynomials
of parameter one evaluated at Y. We need only their degrees, their
lowering identity and their inner products. All are proved here.
-/

noncomputable section
namespace Threshold.Lag
open Polynomial

def L (r : ℝ) : ℕ → ℝ[X]
| 0 => 1
| n+1 => C ((n:ℝ)+1)⁻¹ * up r n (L r n)

lemma L_succ (r : ℝ) (n : ℕ) :
    L r (n+1) = C ((n:ℝ)+1)⁻¹ * up r n (L r n) := rfl

lemma up_L (r : ℝ) (n : ℕ) :
    up r n (L r n) = C ((n:ℝ)+1) * L r (n+1) := by
  have hp : (n:ℝ)+1 ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos).ne'
  rw [L_succ r n,← mul_assoc,← map_mul,mul_inv_cancel₀ hp,map_one,one_mul]

lemma down_L (r : ℝ) (n : ℕ) :
    down ((n:ℝ)+1) (L r (n+1)) = C ((n:ℝ)+2) * L r n := by
  induction n with
  | zero =>
    rw [L_succ r 0,down_C,commute]
    norm_num [L,down,E,up]
  | succ n ih =>
    rw [L_succ r (n+1),down_C,commute,Nat.cast_succ,add_sub_cancel_right,ih,up_C,up_L]
    have hp : (n:ℝ)+1+1 ≠ 0 :=
      (add_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) one_pos).ne'
    rw [show C ((n:ℝ)+2) * (C ((n:ℝ)+1) * L r (n+1)) +
        C (2*((n:ℝ)+1)+2) * L r (n+1) =
        C ((n:ℝ)+1+1) * (C ((n:ℝ)+1+2) * L r (n+1)) by
          simp only [map_add,map_mul,map_ofNat,map_one]; ring,
        ← mul_assoc,← map_mul,inv_mul_cancel₀ hp,map_one,one_mul]

lemma L_deg (r : ℝ) (n : ℕ) : (L r n).natDegree ≤ n := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    rw [L_succ r n,up]
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    · apply natDegree_mul_le.trans
      rw [natDegree_C]
      omega
    · have h := natDegree_derivative_le (L r n)
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega
    · rw [Y,mul_assoc]
      apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add]
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega

lemma inner_adj {r : ℝ} (hr : 0 < r) (n : ℕ) (f : ℝ[X]) :
    ((n:ℝ)+1) * M r (L r (n+1) * f) = M r (L r n * down n f) := by
  rw [← adjoint hr,up_L,mul_assoc,M_C]

lemma inner_lt {r : ℝ} (hr : 0 < r) (n j : ℕ) (hj : j < n) :
    M r (L r n * L r j) = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have hp : (n:ℝ)+1 ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos).ne'
    refine (mul_eq_zero.mp ?_).resolve_left hp
    rw [inner_adj hr]
    cases j with
    | zero =>
      rw [show down n (L r 0) = C (n:ℝ) * L r 0 by simp [L,down,E],
        mul_left_comm (L r n) (C _),M_C]
      by_cases hn : n = 0
      · simp [hn]
      rw [ih 0 (by omega),mul_zero]
    | succ j =>
      have hd : down n (L r (j+1)) =
          C ((j:ℝ)+2)*L r j + C ((n:ℝ)-(j+1)) * L r (j+1) := by
        rw [← down_L,down,down,map_sub]
        ring
      rw [hd,mul_add,mul_left_comm (L r n) (C _),mul_left_comm (L r n) (C _),
        M_add,M_C,M_C,ih j (by omega),mul_zero,zero_add]
      by_cases hn : n = j+1
      · simp [hn]
      rw [ih (j+1) (by omega),mul_zero]

lemma inner_diag {r : ℝ} (hr : 0 < r) (n : ℕ) :
    M r (L r n * L r n) = (n:ℝ)+1 := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    have h := inner_adj hr n (L r (n+1))
    have hd : down n (L r (n+1)) =
        C ((n:ℝ)+2)*L r n - L r (n+1) := by
      rw [← down_L,down,down,map_add,map_one]
      ring
    rw [hd,mul_sub,mul_left_comm (L r n) (C _),M_sub,M_C,ih,mul_comm (L r n) (L r (n+1)),
      inner_lt hr _ _ (Nat.lt_succ_self _)] at h
    apply mul_left_cancel₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (one_pos : (0:ℝ)<1)).ne'
    rw [h,Nat.cast_succ]
    ring

end Threshold.Lag

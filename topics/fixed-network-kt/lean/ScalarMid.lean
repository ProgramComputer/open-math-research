import ScalarRatio
import ScalarConvex

/-! Control the endpoint spread of the next prediction by the midpoint defect. -/
namespace Gossip
open Real

private theorem ratio_id (n : ℕ) {s : ℝ} (hs : |s| ≤ n) :
    F (n+1) s ^2 =
      R (((n:ℝ)+1+s)/2) * R (((n:ℝ)+1-s)/2) * (F n s ^2 - h n s ^2) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hs
  have hx : 0 < ((n:ℝ)+1+s)/2 := by linarith
  have hy : 0 < ((n:ℝ)+1-s)/2 := by linarith
  have gx := Gamma_pos_of_pos hx
  have gy := Gamma_pos_of_pos hy
  unfold h F R
  rw [Nat.factorial_succ, Nat.cast_succ,
    show ((n:ℝ)+1+1+s)/2 = ((n:ℝ)+1+s)/2+1/2 by ring,
    show ((n:ℝ)+1+1-s)/2 = ((n:ℝ)+1-s)/2+1/2 by ring, pow_succ]
  push_cast
  have hx' : 0 < (n:ℝ)+1+s := by linarith
  have hy' : 0 < (n:ℝ)+1-s := by linarith
  field_simp
  ring

private theorem algebra {A B H t : ℝ} (ha : 0 < A) (hb : 0 < B) (ht : 1 ≤ t)
    (h1 : B^2 ≤ A^2 - H^2) (h2 : B^2 ≤ (1 - 1/(9*t))*A^2) :
    A^2 + t*H^2 ≤ 20 * (A-B) * ((t+1)*A) := by
  have tp : 0 < t := by linarith
  have hba : B ≤ A := by nlinarith [sq_nonneg H]
  have h3 : A^2 ≤ 9*t*(A^2-B^2) := by
    field_simp at h2
    linarith
  linarith only [h3, mul_le_mul_of_nonneg_left h1 tp.le,
    mul_nonneg tp.le (sq_nonneg (A-B)),mul_nonneg (sub_nonneg.mpr hba) ha.le]

theorem endpoint (n : ℕ) {s : ℝ} (hs : |s| ≤ n) :
    |h (n+1) (s+1) - h (n+1) (s-1)| ≤ 40 * gap n s 0 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hs
  have hx : 0 < ((n:ℝ)+1+s)/2 := by linarith
  have hy : 0 < ((n:ℝ)+1-s)/2 := by linarith
  have ht : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have p := R_pos hx
  have q := R_pos hy
  have A := F_pos n hs
  have B := F_pos (n+1) (s:=s) (by rw [Nat.cast_succ]; linarith)
  have r := ratio_id n hs
  have nm : 0 ≤ F n s ^2 - h n s ^2 :=
    nonneg_of_mul_nonneg_right (by rw [← r]; exact sq_nonneg _) (mul_pos p q)
  have u := (mul_le_mul_of_nonneg_left (R_le hy) p.le).trans (le_of_eq (mul_one _))
  have h₁ := (le_of_eq r).trans (mul_le_of_le_one_left nm (u.trans (R_le hx)))
  have h₂ := (le_of_eq r).trans ((mul_le_mul_of_nonneg_right
    (u.trans (R_strict hx ht (by linarith))) nm).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _))
        (p.le.trans (R_strict hx ht (by linarith)))))
  have alg := algebra A B ht h₁ h₂
  have eq : (h (n+1) (s+1) - h (n+1) (s-1)) * (((n:ℝ)+1+1)*F n s) =
      2 * (F n s ^2 + ((n:ℝ)+1)*h n s^2) := by
    rw [h, h, F_plus n hs, F_minus n hs, Nat.cast_succ]
    unfold h
    field_simp
    ring
  have nonneg : 0 ≤ h (n+1) (s+1) - h (n+1) (s-1) :=
    nonneg_of_mul_nonneg_left (by rw [eq]; positivity) (by positivity)
  rw [abs_of_nonneg nonneg]
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)+1+1)*F n s by positivity)
  rw [eq]
  simp only [gap,zero_mul,add_zero]
  linarith only [alg]

end Gossip

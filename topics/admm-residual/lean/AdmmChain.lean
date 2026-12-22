import AdmmPotential
import AdmmVariance

/-! Iteration of the potential inequality, retaining variation in the first
block and the two means. No assumption is made about the first z value. -/

open scoped InnerProductSpace
namespace Admm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a b : ℝ} {x z u : ℕ → H} {F G : ℕ → ℝ} {n : ℕ}

private lemma first_pair (a b : ℝ) (x z u X Y : H) (F G : ℝ) :
    pot 1 x z u (0:H) Y F G + 2*⟪u+(x+z),x-Y⟫_ℝ - 2*F +
    (a-1)*‖x‖^2 + b*‖z‖^2 + 2*⟪Y,x⟫_ℝ +
    (2*F - a*‖x‖^2) + (2*G - b*‖z‖^2) + 2*‖X-Y‖^2 =
    ‖u+(x+z)‖^2 + diffWeight 1 * ‖X-x‖^2 +
       ‖((1:ℝ)+1) • X - x - Y‖^2 := by
  simp only [pot, diffWeight, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_comm, inner_zero_right]
  ring

private def Running (a b : ℝ) (x z u : ℕ → H) (F G : ℕ → ℝ)
    (Y : H) (k : ℕ) : Prop :=
  ∃ (E J : H) (M : ℝ), u 0 = u k + (E + J) ∧
    2 * ‖E - x 1 - (((k:ℝ)-2) • x k) - Y‖^2 ≤ max 1 ((k:ℝ)-2)*M ∧
    pot k (x k) (z k) (u k) (z k - z (k-1)) Y (F k) (G k) +
      2*⟪u 0,x 1-Y⟫_ℝ - 2*F 1 +
      (a-1)*(1/k*‖E‖^2) + b*(1/k*‖J‖^2) + 2*⟪Y,E⟫_ℝ + M ≤ ‖u 0‖^2

set_option maxHeartbeats 1500000 in
private lemma initial (ha : 1 ≤ a) (hb : 0 < b) (D : Data n a b x z u F G)
    (hn : 2 ≤ n) (Y : H) : Running a b x z u F G Y 2 := by
  have h1 : 1 ≤ n := by omega
  have h01 : u 0 = u 1 + (x 1 + z 1) := D.step 1 le_rfl h1
  have h12 : u 1 = u 2 + (x 2 + z 2) := D.step 2 (by decide) hn
  have st := step_bound (k:=1) le_rfl ha hb (x 1) (z 1) (x 2) (z 2) (u 1) (u 2)
    (z 1 - z 0) Y (F 1) (G 1) (F 2) (G 2) h12
    (D.lowF 2 (by decide) hn) (D.lowG 2 (by decide) hn)
    (D.cmpF 1 2 le_rfl h1 (by decide) hn) (D.cmpF 2 1 (by decide) hn le_rfl h1)
    (D.cmpG 1 2 le_rfl h1 (by decide) hn) (D.cmpG 2 1 (by decide) hn le_rfl h1)
  have fi := first_pair a b (x 1) (z 1) (u 1) (x 2) Y (F 1) (G 1)
  rw [← h01] at fi
  have hx := mul_le_mul_of_nonneg_left (mean_step (k:=1) le_rfl (x 1) (x 2))
    (sub_nonneg.mpr ha)
  have hz := mul_le_mul_of_nonneg_left (mean_step (k:=1) le_rfl (z 1) (z 2)) hb.le
  refine ⟨x 1 + x 2, z 1 + z 2, 2*‖x 2-Y‖^2, ?_, ?_, ?_⟩
  · rw [h01, h12]
    abel
  · norm_num
  · have hp : pot 1 (x 1) (z 1) (u 1) (z 1 - z 0) Y (F 1) (G 1) =
        pot 1 (x 1) (z 1) (u 1) (0:H) Y (F 1) (G 1) := by simp [pot]
    rw [hp, sub_self, zero_smul, zero_add, one_smul] at st
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, one_add_one_eq_two, one_div_one] at hx hz st fi ⊢
    rw [inner_add_right]
    linarith only [st, fi, hx, hz, D.lowF 1 le_rfl h1, D.lowG 1 le_rfl h1]


set_option maxHeartbeats 1000000 in
private lemma advance (ha : 1 ≤ a) (hb : 0 < b) (D : Data n a b x z u F G)
    {k : ℕ} (hk : 2 ≤ k) (hn : k+1 ≤ n)
    (Y : H) (ih : Running a b x z u F G Y k) : Running a b x z u F G Y (k+1) := by
  obtain ⟨E,J,M,hu,hm,hi⟩ := ih
  have hk' : 1 ≤ k := by omega
  have hk1 : 1 ≤ k+1 := by omega
  have hk2 : k ≤ n := by omega
  have hc : 1 ≤ (k : ℝ) := by exact_mod_cast hk'
  have hr : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hcase : (k:ℝ) = 2 ∨ 3 ≤ (k:ℝ) := by
    exact_mod_cast (show k = 2 ∨ 3 ≤ k by omega)
  have upd : u k = u (k+1) + (x (k+1) + z (k+1)) := D.step (k+1) hk1 hn
  have st := step_bound hc ha hb (x k) (z k) (x (k+1)) (z (k+1)) (u k) (u (k+1))
    (z k - z (k-1)) Y (F k) (G k) (F (k+1)) (G (k+1)) upd
    (D.lowF _ hk1 hn) (D.lowG _ hk1 hn)
    (D.cmpF _ _ hk' hk2 hk1 hn) (D.cmpF _ _ hk1 hn hk' hk2)
    (D.cmpG _ _ hk' hk2 hk1 hn) (D.cmpG _ _ hk1 hn hk' hk2)
  have hx := mul_le_mul_of_nonneg_left (mean_step hc E (x (k+1))) (sub_nonneg.mpr ha)
  have hz := mul_le_mul_of_nonneg_left (mean_step hc J (z (k+1))) hb.le
  refine ⟨E+x (k+1), J+z (k+1), M + diffWeight k * ‖x (k+1)-x k‖^2, ?_, ?_, ?_⟩
  · rw [hu, upd]
    abel
  · rw [Nat.cast_add, Nat.cast_one]
    have he : E+x (k+1)-x 1-((k:ℝ)+1-2) • x (k+1)-Y =
        (E-x 1-((k:ℝ)-2) • x k-Y) - ((k:ℝ)-2) • (x (k+1)-x k) := by
      simp only [add_smul, sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact spread_step hr _ hm hcase
  · rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, inner_add_right Y E]
    have hs := le_of_add_le_of_nonneg_left st (sq_nonneg _)
    linarith only [hi, hs, hx, hz]

theorem chain (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 0 < b) (D : Data n a b x z u F G) :
    ∃ (E J : H) (M : ℝ), u 0 = u n + (E + J) ∧
    2 * ‖E - (n : ℝ) • x n - (x 1 - x n)‖^2 ≤ ((n:ℝ)-2)*M ∧
    pot n (x n) (z n) (u n) (z n - z (n-1)) (x n) (F n) (G n) +
      2*⟪u 0,x 1-x n⟫_ℝ - 2*F 1 +
      (a-1)*(1/n*‖E‖^2) + b*(1/n*‖J‖^2) + 2*⟪x n,E⟫_ℝ + M ≤ ‖u 0‖^2 := by
  have all : ∀ k, 2 ≤ k → k ≤ n → Running a b x z u F G (x n) k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun h => initial ha hb D h (x n)
    | succ k hk ih => exact fun h => advance ha hb D hk h (x n) (ih (by omega))
  obtain ⟨E,J,M,hu,hm,hi⟩ := all n (by omega) le_rfl
  refine ⟨E,J,M,hu,?_,hi⟩
  have hnr : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : E-x 1-((n:ℝ)-2) • x n-x n = E-(n:ℝ) • x n-(x 1-x n) := by
    rw [sub_smul, two_smul]
    abel
  rw [he, max_eq_right (by linarith : 1 ≤ (n:ℝ)-2)] at hm
  exact hm

end Admm

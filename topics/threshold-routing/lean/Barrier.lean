import Comparison

/-! A bounded perturbation gains a uniform amount of drift everywhere
except at the empty state. This replaces any appeal to a convergence
theorem for finite Markov decision processes. -/
noncomputable section
namespace Routing.System
variable (M : System)

def t := (M.rate + 2)⁻¹
def gap := M.t ^ (M.a + M.b)
def wall (n : ℕ) := 1 - M.t ^ n
def tilt (v : Table) (c : ℝ) : Table := fun i j => v i j + c * M.wall (i+j)

theorem t_pos : 0 < M.t := inv_pos.mpr (by linarith only [M.pos])
theorem t_le : M.t ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [M.pos])
theorem gap_pos : 0 < M.gap := pow_pos M.t_pos _
theorem wall_nn (n : ℕ) : 0 ≤ M.wall n :=
  sub_nonneg.mpr (pow_le_one₀ M.t_pos.le M.t_le)

theorem wall_le (n : ℕ) : M.wall n ≤ 1 :=
  sub_le_self _ (pow_nonneg M.t_pos.le _)

theorem tilt_empty (v : Table) (c : ℝ) : M.tilt v c 0 0 = v 0 0 := by
  simp [tilt, wall]

theorem prev_wall {n : ℕ} (hn : 0 < n) :
    M.wall (n-1) = 1 - (M.rate+2)*M.t^n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hc : M.rate + 2 ≠ 0 := by linarith only [M.pos]
  simp only [wall, Nat.succ_sub_one, pow_succ', ← mul_assoc, t, mul_inv_cancel₀ hc, one_mul]

theorem down_weight {n : ℕ} (hn : 0 < n) (hn' : n ≤ M.a + M.b) :
    (M.h+M.l) + (n:ℝ) * M.wall (n-1) + M.gap ≤
      (M.h+M.l+n) * M.wall n := by
  have en : (1:ℝ) ≤ n := by exact_mod_cast hn
  have le : (n:ℝ) ≤ (M.a:ℝ) + M.b := by exact_mod_cast hn'
  have h : M.h + M.l + n + 1 ≤ (n:ℝ)*(M.rate+2) := by
    have hv := mul_le_mul_of_nonneg_right en (show 0 ≤ M.rate+2 by linarith only [M.pos])
    unfold rate at hv ⊢
    linarith only [hv, le]
  have eg : M.gap ≤ M.t ^ n := pow_le_pow_of_le_one M.t_pos.le M.t_le hn'
  rw [M.prev_wall hn, wall]
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg M.t_pos.le n), eg]

variable {M} {v w : Table} {c D : ℝ}

theorem wall_shift (hD : 0 ≤ D) (hc : 0 ≤ c) (e : v = M.tilt w c)
    {i j} (hv : M.valid i j) (hn : 0 < i+j) :
    M.drift D v i j + c*M.gap ≤ M.drift D w i j := by
  have hi : ∀ k m, v k m ≤ w k m + c := by
    intro k m
    rw [e, tilt]
    exact add_le_add_right (mul_le_of_le_one_right hc (M.wall_le _)) _
  obtain ⟨a,b⟩ := arrive_le (M := M) (hi i j) (fun _ => hi _ _) (fun _ => hi _ _)
  have da : (i:ℝ) * v (i-1) j = i*(w (i-1) j + c * M.wall (i+j-1)) := by
    by_cases h : i = 0
    · simp [h]
    rw [e, tilt, show i-1+j=i+j-1 by omega]
  have db : (j:ℝ) * v i (j-1) = j*(w i (j-1) + c * M.wall (i+j-1)) := by
    by_cases h : j = 0
    · simp [h]
    rw [e, tilt, show i+(j-1)=i+j-1 by omega]
  have hw := M.down_weight hn (Nat.add_le_add hv.1 hv.2)
  rw [Nat.cast_add] at hw
  have x : v i j = w i j + c * M.wall (i+j) := by rw [e, tilt]
  unfold drift rhs coeff
  rw [x,da,db]
  linarith only [mul_le_mul_of_nonneg_left hw hc, mul_nonneg hD (mul_nonneg hc (M.wall_nn (i+j))),
    mul_le_mul_of_nonneg_left a M.h0, mul_le_mul_of_nonneg_left b M.l0]

end Routing.System
end

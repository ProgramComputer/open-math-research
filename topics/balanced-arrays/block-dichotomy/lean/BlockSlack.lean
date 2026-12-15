import BlockArithmetic

namespace Blocks
/-- A nonlinear ceiling has a downward jump in its first differences. -/
theorem corner (d r : ℕ) (hr : 0 < r) (h : ¬ r ∣ d) :
    ∃ i, i+2 ≤ r ∧ used d r i + used d r (i+2) < 2*used d r (i+1) := by
  by_contra! bad
  have inc : ∀ j, j+1 ≤ r → used d r j + used d r 1 ≤ used d r (j+1) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : used d r 0 ≤ 0 := (used_le_iff hr).mpr (by simp)
      change used d r 0 + used d r 1 ≤ used d r 1
      omega
    | succ j ih =>
      intro hj
      have := bad j hj
      specialize ih (by omega)
      change used d r (j+1) + used d r 1 ≤ used d r (j+2)
      omega
  have lin : ∀ j, j ≤ r → j * used d r 1 ≤ used d r j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (inc j hj)
  have lo : d ≤ used d r 1 * r := by
    simpa using (used_le_iff (d:=d) (k:=1) hr).mp le_rfl
  have hi := (lin r le_rfl).trans ((used_le_iff (a:=d) hr).mpr le_rfl)
  rw [Nat.mul_comm] at lo
  exact h ⟨_, le_antisymm lo hi⟩

theorem period (d r i t : ℕ) (hr : 0 < r) :
    used d r (r*t+i) = d*t + used d r i := by
  unfold used
  rw [show d*(r*t+i)+r-1=r*(d*t)+(d*i+r-1) by
        rw [Nat.mul_add, Nat.mul_left_comm d r]; omega, Nat.mul_add_div hr]

/-- t measures full periods, b the remaining height, j the quota offset. -/
def slack (d r b j : ℕ) := b - (used d r j + j)

theorem room (d r b j : ℕ) (hr : 0 < r) (hb : d+r ≤ b) (hj : j ≤ r) :
    used d r j + j ≤ b := by
  have : used d r j ≤ d := (used_le_iff hr).mpr (Nat.mul_le_mul_left _ hj)
  omega

theorem fit (d r b j t : ℕ) (hr : 0 < r) (hb : d+r ≤ b) (hj : j ≤ r) :
    r*t+j ≤ top ((d+r)*t+b) d r := by
  apply (top_iff hr).mpr
  rw [period _ _ _ _ hr, Nat.add_mul]
  have := room d r b j hr hb hj
  omega

theorem convert_base (d r b j t : ℕ) (hr : 0 < r) (hb : d+r ≤ b) (hj : j ≤ r) :
    base ((d+r)*t+b) d r (r*t+j) = (r*t+j+slack d r b j).choose (slack d r b j) := by
  unfold base
  rw [period _ _ _ _ hr, Nat.add_mul]
  have := room d r b j hr hb hj
  rw [show d*t+r*t+b-(d*t+used d r j)=r*t+j+slack d r b j by unfold slack; omega,
      Nat.choose_symm_add]

theorem base_lower (d r b j t : ℕ) (hr : 0 < r) (hb : d+r ≤ b) (hj : j ≤ r) :
    t ^ slack d r b j ≤
    (slack d r b j).factorial * base ((d+r)*t+b) d r (r*t+j) := by
  rw [convert_base _ _ _ _ _ hr hb hj, ← Nat.descFactorial_eq_factorial_mul_choose]
  apply le_trans _ (Nat.pow_sub_le_descFactorial _ _)
  have := Nat.le_mul_of_pos_left t hr
  apply Nat.pow_le_pow_left
  omega

theorem base_upper (d r b j t : ℕ) (hr : 0 < r) (hb : d+r ≤ b) (hj : j ≤ r) (ht : 0 < t) :
    base ((d+r)*t+b) d r (r*t+j) ≤ (r+b) ^ slack d r b j * t ^ slack d r b j := by
  rw [convert_base _ _ _ _ _ hr hb hj, ← mul_pow, Nat.add_mul]
  apply (Nat.choose_le_pow _ _).trans
  apply Nat.pow_le_pow_left
  have := Nat.le_mul_of_pos_right b ht
  have := room d r b j hr hb hj
  unfold slack
  omega

def limit (d r b i : ℕ) :=
  (slack d r b i).factorial * (slack d r b (i+2)).factorial * ((r+b)^slack d r b (i+1))^2

theorem reverse_base (d r b i t : ℕ) (hr : 0 < r) (hb : d+r ≤ b) (hi : i+2 ≤ r)
    (hj : used d r i + used d r (i+2) < 2*used d r (i+1)) (ht : limit d r b i < t) :
    base ((d+r)*t+b) d r (r*t+i+1)^2 <
    base ((d+r)*t+b) d r (r*t+i) * base ((d+r)*t+b) d r (r*t+i+2) := by
  have ht0 : 0 < t := by omega
  have hl := base_lower d r b i t hr hb (by omega)
  have hr' := base_lower d r b (i+2) t hr hb hi
  have hc := base_upper d r b (i+1) t hr hb (by omega) ht0
  have gap : slack d r b (i+1)*2+1 ≤ slack d r b i + slack d r b (i+2) := by
    have := room d r b i hr hb (by omega)
    have := room d r b (i+1) hr hb (by omega)
    have := room d r b (i+2) hr hb hi
    unfold slack
    omega
  rw [Nat.add_assoc (r*t) i 1, Nat.add_assoc (r*t) i 2]
  apply Nat.lt_of_mul_lt_mul_left (a := (slack d r b i).factorial * (slack d r b (i+2)).factorial)
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)
    _ = limit d r b i * t ^ (slack d r b (i+1)*2) := by
      rw [mul_pow, ← pow_mul t, ← Nat.mul_assoc]; rfl
    _ < t * t ^ (slack d r b (i+1)*2) :=
        Nat.mul_lt_mul_of_pos_right ht (Nat.pow_pos ht0)
    _ = t ^ (slack d r b (i+1)*2+1) := by rw [pow_succ',pow_mul]
    _ ≤ t ^ (slack d r b i + slack d r b (i+2)) := Nat.pow_le_pow_right ht0 gap
    _ = _ := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul hl hr'
    _ = _ := by ring
end Blocks

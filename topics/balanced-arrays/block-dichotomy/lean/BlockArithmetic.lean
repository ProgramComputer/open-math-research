import BlockCount
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Blocks
theorem top_iff {n d r k : ℕ} (hr : 0 < r) :
    k ≤ top n d r ↔ used d r k + k ≤ n := by
  unfold top
  rw [Nat.le_div_iff_mul_le (by omega : 0 < d+r), Nat.mul_add, mul_comm k d]
  constructor
  · intro h
    have hkn := Nat.le_of_mul_le_mul_right (show k*r ≤ n*r by omega) hr
    have h' : used d r k ≤ n-k := (used_le_iff hr).2 (by rw [Nat.sub_mul]; omega)
    omega
  · intro h
    have h' := (used_le_iff (d:=d) (k:=k) (a:=n-k) hr).1 (by omega)
    have hm := Nat.mul_le_mul_right r (show k ≤ n by omega)
    rw [Nat.sub_mul] at h'
    omega

theorem base_pos {n d r k : ℕ} (hr : 0 < r) (h : k ≤ top n d r) : 0 < base n d r k := by
  have := (top_iff hr).1 h
  exact Nat.choose_pos (by omega)

theorem base_zero {n d r k : ℕ} (hr : 0 < r) (h : top n d r < k) : base n d r k = 0 := by
  have := (top_iff (d:=d) (k:=k) (n:=n) hr).not.mp (by omega)
  exact Nat.choose_eq_zero_of_lt (by omega)

private theorem choose_strict (N i : ℕ) (h : i+2 ≤ N) :
    N.choose i * N.choose (i+2) < (N.choose (i+1))^2 := by
  apply Nat.lt_of_mul_lt_mul_left (a := (N-i)*(i+2))
  have hp := Nat.choose_pos (show i+1 ≤ N by omega)
  calc
    _ = (N.choose (i+1) * (i+1)) * (N.choose (i+1) * (N-(i+1))) := by
      rw [Nat.choose_succ_right_eq N i, ← Nat.choose_succ_right_eq N (i+1)]
      ring
    _ = ((i+1)*(N-(i+1))) * (N.choose (i+1))^2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right
      (calc (i+1)*(N-(i+1)) ≤ (i+1)*(N-i) := Nat.mul_le_mul_left _ (by omega)
            _ < (i+2)*(N-i) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            _ = _ := mul_comm _ _) (by rw [sq]; exact Nat.mul_pos hp hp)

private theorem pull_apart (a b i : ℕ) (h : i+2 ≤ b) (hab : b ≤ a) :
    (a+1).choose i * b.choose (i+2) ≤ a.choose i * (b+1).choose (i+2) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (a+1-i)*(b+1) by exact Nat.mul_pos (by omega) (by omega))
  calc
    _ = (a.choose i * (a+1)) * ((b+1).choose (i+2) * (b+1-(i+2))) := by
      rw [Nat.choose_mul_succ_eq a i, ← Nat.choose_mul_succ_eq b (i+2)]
      ring
    _ = (a.choose i * (b+1).choose (i+2)) * ((a+1)*(b+1-(i+2))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [Nat.mul_sub, Nat.sub_mul]
      apply Nat.sub_le_sub_left
      rw [mul_comm i]
      exact Nat.mul_le_mul (by omega) (by omega))

private theorem apart_strict (N i p : ℕ) (h : i+2+p ≤ N) :
    (N+p).choose i * (N-p).choose (i+2) < (N.choose (i+1))^2 := by
  induction p with
  | zero => simpa using choose_strict N i h
  | succ p ih =>
    have h' := pull_apart (N+p) (N-(p+1)) i (by omega) (by omega)
    rw [show N-(p+1)+1 = N-p by omega] at h'
    exact h'.trans_lt (ih (by omega))

theorem used_mul (a r k : ℕ) (hr : 0 < r) : used (r*a) r k = a*k := by
  unfold used
  rw [mul_assoc, show r * (a*k)+r-1 = r*(a*k)+(r-1) by omega,
      Nat.mul_add_div hr, Nat.div_eq_of_lt (by omega), add_zero]

theorem base_strict (n d r i : ℕ) (hr : 0 < r) (hd : r ∣ d)
    (hi : i+2 ≤ top n d r) :
    base n d r i * base n d r (i+2) < base n d r (i+1)^2 := by
  obtain ⟨a,rfl⟩ := hd
  have h := (top_iff hr).1 hi
  rw [used_mul _ _ _ hr, Nat.mul_add, Nat.mul_two] at h
  simp only [base, used_mul _ _ _ hr, Nat.mul_add, Nat.mul_one, Nat.mul_two]
  have h' := apart_strict (n-(a*i+a)) i a (by omega)
  rw [show n-(a*i+a)+a=n-a*i by omega, show n-(a*i+a)-a=n-(a*i+(a+a)) by omega] at h'
  exact h'
end Blocks

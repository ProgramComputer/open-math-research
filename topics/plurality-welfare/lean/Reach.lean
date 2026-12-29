import VoteClaim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace Vote
variable {p : ℝ} {n m r s : ℕ}

theorem bounds (hp : 0 ≤ p) (h : p ≤ 1) (m r : ℕ) :
    0 ≤ reach p m r ∧ reach p m r ≤ 1 := by
  induction m generalizing r with
  | zero => cases r <;> simp [reach]
  | succ m ih =>
    cases r with
    | zero => simp [reach]
    | succ r =>
      rw [reach]
      constructor
      · exact add_nonneg (mul_nonneg hp (ih r).1) (mul_nonneg (sub_nonneg.mpr h) (ih _).1)
      · linarith only [mul_le_mul_of_nonneg_left (ih r).2 hp,
          mul_le_mul_of_nonneg_left (ih (r+1)).2 (sub_nonneg.mpr h)]

theorem order (hp : 0 ≤ p) (h : p ≤ 1) (m : ℕ) (hrs : r ≤ s) :
    reach p m s ≤ reach p m r := by
  induction m generalizing r s with
  | zero => cases r <;> cases s <;> simp_all [reach]
  | succ m ih =>
    cases r with
    | zero => exact (bounds hp h _ _).2
    | succ r =>
      cases s with
      | zero => omega
      | succ s =>
        rw [reach, reach]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) hp)
          (mul_le_mul_of_nonneg_left (ih hrs) (sub_nonneg.mpr h))

theorem impossible (p : ℝ) (h : m < r) : reach p m r = 0 := by
  induction m generalizing r with
  | zero => cases r <;> simp_all [reach]
  | succ m ih =>
    cases r with
    | zero => omega
    | succ r => rw [reach, ih (r := r) (by omega), ih (r := r+1) (by omega)]; ring

theorem all_success (p : ℝ) (m : ℕ) : reach p m m = p^m := by
  induction m with
  | zero => simp [reach]
  | succ m ih => rw [reach, ih, impossible p (Nat.lt_succ_self m), pow_succ]; ring

theorem first_eq (p : ℝ) (m : ℕ) : reach p m 1 = 1 - (1-p)^m := by
  induction m with
  | zero => simp [reach]
  | succ m ih => rw [reach, reach, ih, pow_succ]; ring

theorem top_gap (p : ℝ) (m : ℕ) :
    reach p (m+1) 1 - reach p (m+1) 2 = (m+1:ℝ)*p*(1-p)^m := by
  induction m with
  | zero => simp [reach]
  | succ m ih =>
    change p*1+(1-p)*reach p (m+1) 1 - (p*reach p (m+1) 1 + (1-p)*reach p (m+1) 2) = _
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = p*(1-reach p (m+1) 1) + (1-p)*(reach p (m+1) 1-reach p (m+1) 2) := by ring
      _ = _ := by rw [ih, first_eq, pow_succ (1-p) m]; ring


theorem first_le (hp : 0 ≤ p) (h : p ≤ 1) (m : ℕ) :
    reach p m 1 ≤ m * p := by
  induction m with
  | zero => simp [reach]
  | succ m ih =>
    have a := (bounds hp h m 1).1
    rw [reach, reach, Nat.cast_succ]
    linarith only [ih, mul_nonneg hp a]

theorem first_ge (hp : 0 ≤ p) (h : p ≤ 1) (hm : 1 ≤ m) :
    p ≤ reach p m 1 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [reach, reach]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (bounds hp h m 1).1]

theorem second_le (hp : 0 ≤ p) (h : p ≤ 1) (m : ℕ) :
    reach p m 2 ≤ m^2 * p^2 := by
  induction m with
  | zero => simp [reach]
  | succ m ih =>
    rw [reach, Nat.cast_succ]
    have nm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith only [ih, mul_le_mul_of_nonneg_left (first_le hp h m) hp,
      mul_nonneg hp (bounds hp h m 2).1, mul_nonneg nm (sq_nonneg p), sq_nonneg p]

end Vote
end

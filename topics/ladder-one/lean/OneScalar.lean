import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace OneLadder
noncomputable section

def q : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x-1
  | 2, x => x^2-4*x+2
  | n+3, x => (x-2)*q (n+2) x - x*q (n+1) x + q n x

theorem qrec (n : ℕ) (x : ℝ) : q (n+3) x = (x-2)*q (n+2) x - x*q (n+1) x + q n x := by rw [q]

def delta (n : ℕ) (x : ℝ) := q (n+1) x ^ 2 - q n x * q (n+2) x

theorem drec (n : ℕ) (x : ℝ) : delta (n+3) x =
    x*delta (n+2) x + (2-x)*delta (n+1) x + delta n x := by
  unfold delta
  rw [qrec (n+2), qrec (n+1), qrec n]
  ring

def bound : ℕ → ℝ
  | 0 => 1
  | 1 => 3/2
  | 2 => 4
  | 3 => 4
  | 4 => 8
  | 5 => 8
  | _+6 => 20

theorem bound_pos (n : ℕ) : 0 < bound n := by
  rcases lt_or_ge n 6 with h|h
  · interval_cases n <;> norm_num [bound]
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+6 := ⟨n-6,by omega⟩
    norm_num [bound]

theorem bound_mono : Monotone bound := by
  apply monotone_nat_of_le_succ
  intro n
  rcases lt_or_ge n 6 with h|h
  · interval_cases n <;> norm_num [bound]
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+6 := ⟨n-6,by omega⟩
    rfl

private def small (n : ℕ) := (-1:ℝ)^n*q n (1/20)

private theorem small_rec (n : ℕ) : small (n+3) =
    (39/20)*small (n+2) - (1/20)*small (n+1) - small n := by
  simp only [small,qrec,pow_succ]
  ring

private theorem small_growth (n : ℕ) :
    0 < small (n+1) ∧ (5/4)*small (n+1) ≤ small (n+2) ∧
      (5/4)*small (n+2) ≤ small (n+3) := by
  induction n with
  | zero => norm_num [small,q]
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    refine ⟨by change 0 < small (n+2); linarith,h2,?_⟩
    rw [small_rec (n+1)]
    linarith

theorem at_bound (n : ℕ) : 0 < (-1:ℝ)^n * q n (bound n)⁻¹ := by
  rcases lt_or_ge n 6 with h|h
  · interval_cases n <;> norm_num [bound,q]
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+6 := ⟨n-6,by omega⟩
    simpa [small, bound, one_div] using (small_growth (k+5)).1

theorem tail_large (n : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    0 < delta n x ∧ delta n x ≤ delta (n+1) x ∧ delta (n+1) x ≤ delta (n+2) x := by
  induction n with
  | zero =>
    norm_num [delta,q]
    constructor
    · nlinarith
    constructor
    · nlinarith [sq_nonneg (x-1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x-1)), sq_nonneg (x-1)]
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    refine ⟨h0.trans_le h1,h2,?_⟩
    rw [drec n]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h2)]

end
end OneLadder

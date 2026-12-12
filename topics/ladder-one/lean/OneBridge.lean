import Mathlib.Tactic.FieldSimp
import OneScalar
import OneRows
namespace OneLadder
open Polynomial
noncomputable section

theorem reciprocal (n : ℕ) (y : ℝ) (hy : 0 < y) :
    (P n).eval (-y) = y^n * q n y⁻¹ := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  rcases lt_or_ge n 3 with hn|hn
  · interval_cases n <;> simp [p0,p1,p2,q] <;> field_simp [hy.ne'] <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
    rw [recP, qrec]
    simp only [eval_sub, eval_add, eval_mul, eval_one, eval_ofNat, eval_X, eval_pow]
    rw [ih (k+2) (by omega), ih (k+1) (by omega), ih k (by omega)]
    simp only [pow_succ]
    field_simp [hy.ne']
    ring

theorem boundary (n : ℕ) : 0 < (-1:ℝ)^n * (P n).eval (-(bound n)) := by
  rw [reciprocal n _ (bound_pos n)]
  have h := mul_pos (pow_pos (bound_pos n) n) (at_bound n)
  linarith only [h]

theorem rescale_delta (n : ℕ) (y : ℝ) (hy : 0 < y) :
    ((P (n+1)).eval (-y))^2 - (P n).eval (-y) * (P (n+2)).eval (-y) =
    (y^(n+1))^2 * delta n y⁻¹ := by
  simp only [reciprocal _ _ hy,delta,pow_succ]
  ring

end
end OneLadder

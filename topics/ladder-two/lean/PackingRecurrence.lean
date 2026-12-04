import Packing

noncomputable section

open Polynomial

namespace LadderTwo

set_option maxHeartbeats 1000000 in
/-- The six-lag scalar recurrence of the ladder packing polynomials. -/
theorem packing_rec (n : ℕ) :
    packingPolynomial (n + 6) =
      (1 + 2 * X) * packingPolynomial (n + 5) + 6 * X * packingPolynomial (n + 4) +
      X * (1 + 7 * X - X ^ 2) * packingPolynomial (n + 3) +
      X ^ 2 * (1 + X) * packingPolynomial (n + 2) +
      X ^ 3 * (X - 1) * packingPolynomial (n + 1) - X ^ 4 * packingPolynomial n := by
  simp only [packingPolynomial_eq_transfer, transferPolynomial, transferStep,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

theorem packing_zero : packingPolynomial 0 = 1 := by
  rw [packingPolynomial_eq_transfer]
  rfl

theorem packing_one : packingPolynomial 1 = 1 + X := by
  rw [packingPolynomial_eq_transfer]
  simp [transferPolynomial, transferStep]

theorem packing_two : packingPolynomial 2 = 1 + 8 * X + 2 * X ^ 2 := by
  simp only [packingPolynomial_eq_transfer, transferPolynomial, transferStep,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

theorem packing_three : packingPolynomial 3 = 1 + 17 * X + 30 * X ^ 2 + 3 * X ^ 3 := by
  simp only [packingPolynomial_eq_transfer, transferPolynomial, transferStep,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

theorem packing_four :
    packingPolynomial 4 = 1 + 26 * X + 121 * X ^ 2 + 82 * X ^ 3 + 5 * X ^ 4 := by
  simp only [packingPolynomial_eq_transfer, transferPolynomial, transferStep,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

theorem packing_five :
    packingPolynomial 5 = 1 + 35 * X + 291 * X ^ 2 + 562 * X ^ 3 + 195 * X ^ 4 + 8 * X ^ 5 := by
  simp only [packingPolynomial_eq_transfer, transferPolynomial, transferStep,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

end LadderTwo

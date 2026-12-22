import AdmmQuestion

open scoped InnerProductSpace
namespace Admm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Data (n : ℕ) (a b : ℝ) (x z u : ℕ → H) (F G : ℕ → ℝ) : Prop where
  step : ∀ i, 1 ≤ i → i ≤ n → u (i-1) = u i + (x i + z i)
  lowF : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ 2 * F i - a * ‖x i‖ ^ 2
  lowG : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ 2 * G i - b * ‖z i‖ ^ 2
  highF : 0 ≤ 2 * ⟪u n + (z n - z (n-1)), x n⟫_ℝ - 2 * F n - a * ‖x n‖ ^ 2
  highG : 0 ≤ 2 * ⟪u n, z n⟫_ℝ - 2 * G n - b * ‖z n‖ ^ 2
  cmpF : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
    0 ≤ 2 * (F j - F i) - 2 * ⟪u i + (z i - z (i-1)), x j - x i⟫_ℝ - a * ‖x j - x i‖ ^ 2
  cmpG : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
    0 ≤ 2 * (G j - G i) - 2 * ⟪u i, z j - z i⟫_ℝ - b * ‖z j - z i‖ ^ 2

def Estimate : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (a b : ℝ) (x z u : ℕ → H) (F G : ℕ → ℝ),
    4 ≤ n → 1 ≤ a → 0 < b → Data n a b x z u F G →
    ((n : ℝ) + a*b/(a+b)) ^ 2 * ‖x n + z n‖ ^ 2 ≤ ‖u 0‖ ^ 2 + ‖z 0‖ ^ 2

end Admm

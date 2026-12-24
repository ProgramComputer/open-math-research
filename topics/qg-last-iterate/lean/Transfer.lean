import Question
import Weights

open scoped RealInnerProductSpace
namespace Growth

/-- Scaling the function also scales each chosen support vector.
The comparator z may be any minimizer. -/
theorem transfer.{v} (bound : ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (p : E) (n : ℕ) (u : ℕ → ℝ) (x g : ℕ → E),
    (∀ (v w : E) (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b=1 →
      F (a • v + b • w) ≤ a*F v+b*F w) →
    (∀ y, F y ≤ ‖y-p‖^2/2) → u 0 = 1 →
    (∀ i < n, u (i+1)=u i/2+Real.sqrt ((u i/2)^2+2)) →
    (∀ i<n, ∀ y, F (x i) + ⟪g i,y-x i⟫ ≤ F y) →
    (∀ i<n, x (i+1)=x i-(u (i+1))⁻¹ • g i) →
    2*u n*F (x n) ≤ ‖x 0-p‖^2) : Claim.{v} := by
  intro E _ _ f L z n u x g hL cv hz upper h0 hs sub step
  let F := fun x => (f x - f z) / L
  let G := fun i => L⁻¹ • g i
  have normCv : ∀ (v w : E) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      F (a • v + b • w) ≤ a * F v + b * F w := by
    intro v w a b ha hb hab
    dsimp only [F]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by
      linarith only [cv v w a b ha hb hab, congrArg (fun s => s * f z) hab]) hL.le
  have normUp : ∀ y, F y ≤ ‖y-z‖^2/2 := by
    intro y
    exact (div_le_iff₀ hL).mpr (by linarith only [upper y z hz])
  have normSub : ∀ i<n, ∀ y, F (x i) + ⟪G i,y-x i⟫ ≤ F y := by
    intro i hi y
    dsimp only [G, F]
    rw [real_inner_smul_left, ← div_eq_inv_mul, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [sub i hi y]) hL.le
  have normStep : ∀ i<n, x (i+1)=x i-(u (i+1))⁻¹ • G i := by
    intro i hi
    rw [step i hi, one_div, mul_inv_rev, smul_smul]
  have h := bound F z n u x G normCv normUp h0 hs normSub normStep
  have hu := (weights u n h0 hs).1
  dsimp only [F] at h
  field_simp at h ⊢
  linarith only [h]
end Growth

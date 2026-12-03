import OriginalPrincipalProjection
import RepositoryFourierPairedRows

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances

/-- On an admissible common contour, bound the error of the unshifted sine
determinant directly, before taking roots of either original polynomial. -/
theorem original_fourier_sine_determinant {k n : ℕ} {θ R z B₀ B₁ M₀ M₁ : ℝ}
    (hk : 2 ≤ k) (hθ : 0 < θ) (hhalf : θ < π/2) :
    let s := (π/sin θ)*cos θ
    0 < R → ‖fourierRowPole s 0‖ < R → (∀ l : ℤ, ‖fourierRowPole s l‖ ≠ R) →
    OriginalFourierBoundaryCaps n k s R B₀ B₁ → OriginalMinorPoleCaps n k s R M₀ M₁ →
    π/s+|(principalLogTilt k s).im| ≤ z → 0 < 1-z^2/2 →
    (M₀+B₀)^2+(M₁+B₁)^2 < (1-z^2/2)^2 →
    0 < scaledOriginalDeterminant k n θ := by
  intro s hR hpr hreg boundary minor ht hc hbudget
  have hsin := sin_pos_of_pos_of_lt_pi hθ (by linarith only [hhalf,pi_pos])
  have hcos := cos_pos_of_mem_Ioo (show θ ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hθ,pi_pos],hhalf⟩)
  have hs : 0 ≤ s := (mul_pos (div_pos pi_pos hsin) hcos).le
  obtain ⟨_,old,next⟩ := centered_errors_at_original_fourier_contour hk hs hR hpr hreg boundary minor
  have hframe : contourNumerator k s (fourierRowPole s 0) /
      (‖contourNumerator k s (fourierRowPole s 0)‖:ℂ) *
      ((‖fourierRowPole s 0‖:ℂ)/fourierRowPole s 0)^(n+1) =
      highAnglePrincipal n k s/(highAngleAmplitude k s:ℂ) := by
    rw [div_mul_eq_mul_div]
    rfl
  rw [hframe] at old next
  exact original_determinant_of_principal_errors hk hθ hhalf (z:=z)
    (b₀:=M₀+B₀) (b₁:=M₁+B₁) old.le next.le ht hc hbudget

#print axioms original_fourier_sine_determinant
end RepositoryQuotientAudit

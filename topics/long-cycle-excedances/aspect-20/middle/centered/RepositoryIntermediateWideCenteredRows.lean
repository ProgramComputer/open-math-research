import RepositoryFourierPairedRows
import RepositoryIntermediateWideMinorSums
import RepositoryMediumWideRootTransfer
import OriginalHighExterior

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances LongCycles LongCycleFinite Real

open private pi_le_row_pole_norm from RepositoryContourCoefficient

/-- Quantitative boundary data for a common circle in the wider intermediate
region. The two bounds concern the literal original Fourier trace. -/
def IntermediateWideBoundaryBounds (n k : ℕ) (s : ℝ) : Prop :=
  let r := ‖fourierRowPole s 0‖
  1 ≤ (n:ℝ)*(π/r)^2 →
  ∃ R : ℝ, r < R ∧ R ≤ (1+3/(k:ℝ))*r ∧
      (∀ l : ℤ, ‖fourierRowPole s l‖ ≠ R) ∧ OriginalFourierBoundaryPair n k s R

/-- The exact pointwise centered estimates for the original old and larger
rows once the two quantitative boundary terms are supplied. -/
theorem original_intermediate_wide_centered_of_boundary {n k : ℕ}
    (hn : 251 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (ha : 20*k ≤ n)
    (boundary : ∀ s : ℝ, 0 ≤ s → IntermediateWideBoundaryBounds n k s) :
    WideCenteredRows n k := by
  intro s hs p r S C T U a Y hm
  obtain ⟨R,hpr,hcap,hregular,hb⟩ := boundary s hs hm
  have hR : 0 < R := (pi_pos.trans_le (pi_le_row_pole_norm s 0)).trans hpr
  exact centered_rows_at_original_fourier_contour (by omega) hs hR hpr hregular hb
    (fun I henc => original_intermediate_wide_minor_sums hn hN hk ha hs I hcap hm henc)

/-- The original intermediate aspect-twenty interlacing from its quantitative
common-circle boundary estimates. -/
theorem original_intermediate_aspect20_interlacing_of_boundary {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (ha : 20*k ≤ n)
    (boundary : ∀ s : ℝ, 0 ≤ s → IntermediateWideBoundaryBounds n k s) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) :=
  original_wide_interlacing_of_centered_and_exterior_of_aspect20 hn hk ha
    (original_intermediate_wide_centered_of_boundary (by omega) hN hk ha boundary)
    (original_high_aspect_ordered_exterior hn hN (by omega) ha)

#print axioms original_intermediate_wide_centered_of_boundary
#print axioms original_intermediate_aspect20_interlacing_of_boundary
end RepositoryQuotientAudit

import CoarseFourCost
import CoarseOriginalLedger

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace OpenMathResearch.LongCycleExcedances
open Finset

/-- Upper-six single-primitive cap with the actual lower aspect in its factorial weight. -/
def smallAspectSingle (lower : ℕ) : ℚ :=
  let idx := coarseShapeIndex (1 / (linearSlabX 0 : ℚ))
  regularBinWeightRat lower 4 * ((coarseZerothTable idx : ℚ) / linearScale) *
    ((coarseStarNumerator 0 : ℚ) / 256) / linearSlabLower 0 ^ 2

/-- The lattice cap supplied by the single-primitive comparison at lower aspect two or three. -/
noncomputable def smallAspectLatticeSingle (lower : ℕ) : ℚ :=
  let outer := cutoffOuterShape 0
  let inner := (((lower - 1 : ℕ) : ℚ) - 1 / (linearSlabK 0 : ℚ)) * outer
  regularBinWeightRat lower 4 * ((cutoffMassNat outer : ℚ) / linearScale) *
    ((cutoffStarNat inner : ℚ) / linearScale) / linearSlabLower 0 ^ 2

theorem small_aspect_lattice_single_le (lower : ℕ) (h : lower = 2 ∨ lower = 3) :
    smallAspectLatticeSingle lower ≤ smallAspectSingle lower := by
  rcases h with h | h <;> subst lower <;> decide +kernel

/-- The product counts and moment shapes come from the upper-six table.
Only the cutoff support and its prefactor use the actual upper aspect. -/
def smallAspectMultipleCost (lower upper : ℕ) (q : ℕ → ℕ) : ℚ :=
  ∑ b ∈ range 241, if 4*(lower-1) < b ∧ b+5 ≤ 5*upper then
    linearSlabLower 0 * upper / (6/5) *
      (((q b : ℚ) - (2^24*coarseSubtract 0 b : ℕ)) / linearScale) *
      ((coarseZerothTable (coarseShapeIndex (coarseBinY lower (linearSlabX 0) b)) : ℚ) /
        linearScale)
    else 0

def smallAspectCost (lower upper : ℕ) (ratio : ℚ) : ℚ :=
  let q := coarseOriginalLedger 0
  coarsePrincipalCost lower q + coarseNonprincipalHead lower (linearSlabX 0) q +
    coarseRegularHead 0 lower q + (smallAspectSingle lower + ratio * smallAspectMultipleCost lower upper q)

theorem small_aspect_cost_margins :
    smallAspectCost 2 3 (1/2) + 19697/10^6 ≤ 54/55 ∧
    smallAspectCost 3 4 (73/109) + 145673/10^6 ≤ 54/55 := by
  constructor <;> decide +kernel

#print axioms small_aspect_lattice_single_le
#print axioms small_aspect_cost_margins
end OpenMathResearch.LongCycleExcedances

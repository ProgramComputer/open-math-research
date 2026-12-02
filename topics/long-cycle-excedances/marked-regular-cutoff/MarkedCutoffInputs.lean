import MarkedRegular
import OriginalOccupationInterlacing
import OccupationHeadBin
import OccupationSlabTable
import OccupationSlabWeights
import OccupationDeterminant
import OccupationOmittedRow
import OccupationUniformMark
import OccupationPrincipal
import OccupationHead
import OccupationCutoffLoss
import OccupationUniform
import OccupationAtomCost
import OccupationMarkedStar
import OccupationGeometry
import OccupationCosts
import OccupationAtom
import OccupationValue
import OccupationTail
import OccupationResidual
import OriginalMarkedMass
import WeightedOccupation
import DegreeSensitiveMark
import AtomDegree
import OccupationBin
import FirstRegularBin
import LiteralPrincipalTilt
import RegularNumeratorBin

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset CycleProbability
open scoped PowerSeries

theorem regular_cutoff_probability_cap {k s : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 2 ≤ k) (hs : k < s) :
    (k:ℝ)^2 * |numeratorDiff k d s| ≤ 1 := by
  have he : s-1+1-0=s := by omega
  have h := regular_numerator_strict_bin (n:=s-1) (t:=0) (lower:=0) (b:=0) hd hk
    (by simp) (by simp) (by omega)
  rw [he] at h
  exact h.trans_eq (by norm_num [regularBinWeight,regularBlockIndex])

/-- The original occupied product differs from its all-cutoff part by terms
with a regular marked factor. The mass and pointwise pole envelopes are explicit. -/
theorem marked_cutoff_inputs {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 2 ≤ k)
    (S : Finset ℤ) (a : ℤ) (C sθ : ℝ) (N : ℕ) (m δ : ℤ → ℝ)
    (hm : ∀ q ∈ S, 1 ≤ m q) (hδ : ∀ q ∈ S, 0 ≤ δ q)
    (reg : ∀ q ∈ S, ∀ j ≤ N, k < j →
      ‖PowerSeries.coeff j (occupiedPrimitive k C sθ a q)‖ ≤ δ q)
    (old : ∀ T ⊆ S, finiteCoeffMass N (∏ q ∈ T, (1+occupiedPrimitive k C sθ a q)) ≤ ∏ q ∈ T, m q)
    (atom : ∀ q ∈ S, finiteCoeffMass N (cutoffAtomFactor k (occupiedPrimitive k C sθ a q)) ≤ m q) :
    ∀ j ≤ N, ‖PowerSeries.coeff j ((∏ q ∈ S, (1+occupiedPrimitive k C sθ a q))-
      ∏ q ∈ S, cutoffAtomFactor k (occupiedPrimitive k C sθ a q))‖ ≤
      (∑ q ∈ S, δ q)*(∏ q ∈ S, m q) := by
  apply marked_regular_product S N _ _ m δ hm hδ _ old atom
  intro q hq j hj
  simp only [cutoffAtomFactor,add_sub_add_left_eq_sub,map_sub,PowerSeries.coeff_monomial]
  by_cases he : j=k
  · subst j
    simpa using hδ q hq
  · rw [if_neg he,sub_zero]
    by_cases h : k<j
    · exact reg q hq j hj h
    · rw [occupied_primitive_below hd (by omega) (by omega : j<k) C sθ a q,norm_zero]
      exact hδ q hq

#print axioms regular_cutoff_probability_cap
#print axioms marked_cutoff_inputs
end OpenMathResearch.LongCycleExcedances

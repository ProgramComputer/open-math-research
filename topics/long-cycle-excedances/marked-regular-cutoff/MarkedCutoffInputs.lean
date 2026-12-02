import MarkedRegular
import FirstRegularBin

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset PowerSeries CycleProbability
open scoped PowerSeries

/-- The marked regular factors and their first-bin probability bound apply
on the same row. Both hypotheses on the product masses remain explicit. -/
theorem marked_cutoff_inputs {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 2 ≤ k)
    {ι : Type*} (S : Finset ι) (N : ℕ) (F G : ι → ℂ⟦X⟧) (m δ : ι → ℝ)
    (hm : ∀ i ∈ S, 1≤m i) (hδ : ∀ i ∈ S, 0≤δ i)
    (reg : ∀ i ∈ S, ∀ j≤N, ‖coeff j (F i-G i)‖ ≤ δ i)
    (old : ∀ T ⊆ S, finiteCoeffMass N (∏ i ∈ T, F i) ≤ ∏ i ∈ T, m i)
    (atom : ∀ i ∈ S, finiteCoeffMass N (G i) ≤ m i) :
    (k:ℝ)*(∑ s ∈ Ico (k+1) (2*k+1), |numeratorDiff k d s|) ≤ 1/2+1/(k:ℝ) ∧
      ∀ j ≤ N, ‖coeff j ((∏ i ∈ S, F i)-(∏ i ∈ S, G i))‖ ≤
        (∑ i ∈ S, δ i)*(∏ i ∈ S, m i) :=
  ⟨first_regular_bin_mass hd hk,marked_regular_product S N F G m δ hm hδ reg old atom⟩

#print axioms marked_cutoff_inputs
end OpenMathResearch.LongCycleExcedances

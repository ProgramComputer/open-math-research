import IntermediateBinomialPeak
import IntermediateResidualGrid
import ColorLoadGrid

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Finset LongCycles PowerSeries OpenMathResearch.LongCycleExcedances
open OpenMathResearch.LongCycleExcedances.ColorAnchor

/-- The beta integral and the sharp Stirling mass at the mode together bound
the complete grid, for every positive mesh denominator. -/
theorem intermediate_grid_mass {n k p : ℕ} (hk : 50 ≤ k) (hn : 4*k ≤ n) (hp : 0 < p) :
    (∑ j ∈ range (p+1), colorLoad n (k-1) ((j:ℝ)/p)) ≤
      (p:ℝ)/((n:ℝ)+1)+(47/100)/√(k:ℝ) := by
  apply color_load_grid_mass hp (by omega) (by omega)
  simpa only [colorLoad,mul_comm ((n.choose (k-1)):ℝ),mul_assoc] using intermediate_mode_bound hk hn

theorem intermediate_grid_mass_two_cycles_of_cutoff {n k p : ℕ} (hk : 250 ≤ k) (hn : 2*k ≤ n) (hp : 0 < p) :
    (∑ j ∈ range (p+1), colorLoad n (k-1) ((j:ℝ)/p)) ≤
      (p:ℝ)/((n:ℝ)+1)+(57/100)/√(k:ℝ) := by
  apply color_load_grid_mass hp (by omega) (by omega)
  simpa only [colorLoad,mul_comm ((n.choose (k-1)):ℝ),mul_assoc] using intermediate_mode_bound_two_cycles_of_cutoff hk hn

private theorem acceptance_step_of_grid {n k p : ℕ} {B : ℝ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hp : 0 < p)
    (hgrid : (∑ j ∈ range (p+1), colorLoad n (k-1) ((j:ℝ)/p)) ≤ B) :
    0 ≤ (p:ℝ)*(realCount (n+1) p k/(p:ℝ)^(n+1)-realCount n p k/(p:ℝ)^n) ∧
    (p:ℝ)*(realCount (n+1) p k/(p:ℝ)^(n+1)-realCount n p k/(p:ℝ)^n) ≤
       B := by
  have hres : 0 < n+1-k := by omega
  have he := original_color_successor_exact hk2 (by omega : k ≤ n+1) p
  have hsub : n-(k-1)=n+1-k := by omega
  have normalized : (p:ℝ)*(realCount (n+1) p k/(p:ℝ)^(n+1)-realCount n p k/(p:ℝ)^n) =
      (coeff (R:=ℝ) p (colorTransform (n+1) (enumerator (n+1) k)) -
       (p:ℝ)*coeff (R:=ℝ) p (colorTransform n (enumerator n k)))/(p:ℝ)^n := by
    rw [original_color_count_eq_transform (by omega) hk2, original_color_count_eq_transform (by omega) hk2,pow_succ]
    field_simp
  rw [normalized]
  constructor
  · apply div_nonneg _ (by positivity)
    obtain ⟨lo,hi⟩ := original_color_successor_lag hk2 (n:=n) p
    exact lo.trans hi
  · apply le_trans _ hgrid
    apply color_lag_grid_upper (show k-1 ≤ n by omega) hp
      (fun i => coeff (R:=ℝ) i (colorTransform (n+1-k) (enumerator (n+1-k) k))) _ he.le
    intro i
    rw [hsub, ←original_color_count_eq_transform hres hk2]
    exact (realCount_bounds _ _ _).2

/-- A single sharp peak controls the actual acceptance gained in the successor.
The difference is multiplied by p after normalizing each count by its own power. -/
theorem intermediate_acceptance_step {n k p : ℕ} (hk : 50 ≤ k) (hc : 4*k ≤ n) (hp : 0 < p) :
    0 ≤ (p:ℝ)*(realCount (n+1) p k/(p:ℝ)^(n+1)-realCount n p k/(p:ℝ)^n) ∧
    (p:ℝ)*(realCount (n+1) p k/(p:ℝ)^(n+1)-realCount n p k/(p:ℝ)^n) ≤
       (p:ℝ)/((n:ℝ)+1)+(47/100)/√(k:ℝ) :=
  acceptance_step_of_grid (by omega) (by omega) hp (intermediate_grid_mass hk hc hp)

/-- A single sharp peak controls the actual acceptance gained in the successor.
The difference is multiplied by p after normalizing each count by its own power. -/
theorem intermediate_acceptance_step_two_cycles_of_cutoff {n k p : ℕ} (hk : 250 ≤ k) (hc : 2*k ≤ n) (hp : 0 < p) :
    0 ≤ (p:ℝ)*(realCount (n+1) p k/(p:ℝ)^(n+1)-realCount n p k/(p:ℝ)^n) ∧
    (p:ℝ)*(realCount (n+1) p k/(p:ℝ)^(n+1)-realCount n p k/(p:ℝ)^n) ≤
       (p:ℝ)/((n:ℝ)+1)+(57/100)/√(k:ℝ) :=
  acceptance_step_of_grid (by omega) (by omega) hp (intermediate_grid_mass_two_cycles_of_cutoff hk hc hp)

/-- Both estimates concern the same original lag. The second carries its
residual acceptance factor and is useful when the color load is large. -/
theorem intermediate_original_lag_bounds {n k p : ℕ} (hn : 840 ≤ n) (hk : 50 ≤ k)
    (hp : 0 < p) (hc : 4*k ≤ n) (hr : 4*p^2 ≤ n) :
    let L := (originalFrontLag n k).coeff p/(p:ℝ)^n
    L ≤ (p:ℝ)/((n:ℝ)+1)+(47/100)/√(k:ℝ) ∧
    (((k:ℝ)*p)/n)*L ≤ (38/25)*∑ j ∈ range (p+1), colorLoad (n-1) (k-1) ((j:ℝ)/p) := by
  exact ⟨(original_lag_le_color_grid hp (by omega) (by omega)).trans (intermediate_grid_mass hk hc hp),
    intermediate_residual_grid_near hn (by omega) hp hc hr⟩

theorem intermediate_grid_mass_two_cycles {n k p : ℕ} (hk : 1500 ≤ k) (hn : 2*k ≤ n) (hp : 0 < p) :
    (∑ j ∈ range (p+1), colorLoad n (k-1) ((j:ℝ)/p)) ≤
      (p:ℝ)/((n:ℝ)+1)+(57/100)/√(k:ℝ) :=
  intermediate_grid_mass_two_cycles_of_cutoff (by omega) hn hp

theorem intermediate_acceptance_step_two_cycles {n k p : ℕ} (hk : 1500 ≤ k) (hc : 2*k ≤ n) (hp : 0 < p) :
    0 ≤ (p:ℝ)*(realCount (n+1) p k/(p:ℝ)^(n+1)-realCount n p k/(p:ℝ)^n) ∧
    (p:ℝ)*(realCount (n+1) p k/(p:ℝ)^(n+1)-realCount n p k/(p:ℝ)^n) ≤
       (p:ℝ)/((n:ℝ)+1)+(57/100)/√(k:ℝ) :=
  intermediate_acceptance_step_two_cycles_of_cutoff (by omega) hc hp


#print axioms intermediate_grid_mass
#print axioms intermediate_acceptance_step
#print axioms intermediate_grid_mass_two_cycles_of_cutoff
#print axioms intermediate_grid_mass_two_cycles
#print axioms intermediate_acceptance_step_two_cycles_of_cutoff
#print axioms intermediate_acceptance_step_two_cycles
#print axioms intermediate_original_lag_bounds
end RepositoryQuotientAudit

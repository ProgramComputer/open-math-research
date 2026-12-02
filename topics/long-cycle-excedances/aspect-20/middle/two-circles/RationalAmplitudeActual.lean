import RationalAmplitudeAllHeights
import IntermediateFrequencyBound
import NumeratorCutoffAdapter

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude
open Finset Real

private theorem nominalFrequency_large {first j : ℕ} (hf : 4 ≤ first) (hj : j ≤ 498) :
    ((j-1:ℕ):ℝ) ≤ ((nominalFrequency first+1:ℕ):ℝ)*(((first:ℝ)/2)/2) := by
  have hceil := ceilDiv_mul_ge (4*maximumDegree+40) first (by omega)
  have hl : 4*(j-1) ≤ (nominalFrequency first+1)*first := by
    calc
      _ ≤ 4*maximumDegree+40 := by norm_num [maximumDegree]; omega
      _ ≤ ceilDiv (4*maximumDegree+40) first*first := hceil
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold nominalFrequency; omega)
  have hR : (4:ℝ)*((j-1:ℕ):ℝ) ≤ ((nominalFrequency first+1:ℕ):ℝ)*(first:ℝ) := by
    exact_mod_cast hl
  linarith only [hR]

private theorem poisson_read (u r : ℝ) (m j : ℕ) :
    poissonCoefficientTerm u r j m = poissonCoefficient r (exp (-u)) m j := by
  unfold poissonCoefficientTerm poissonCoefficient
  rw [←exp_nat_mul]
  have h : (m:ℝ)* -u = -(m:ℝ)*u := by ring
  rw [h]
  ring

private theorem checkedFrequencies : AllFrequencies := by
  intro s first k hk hu j hj hjk hf
  let u : ℝ := (first:ℝ)/2
  let r := numeratorRadius s
  let F := nominalFrequency first
  have hu₀ : 0 < u := by
    have hf' : (4:ℝ) ≤ first := by exact_mod_cast hf
    dsimp only [u]
    linarith
  have hs : 0 ≤ s := hu₀.le.trans hu
  have hcut : ((j-1:ℕ):ℝ) ≤ ((F+1:ℕ):ℝ)*(u/2) :=
    nominalFrequency_large hf (by omega)
  have h := RepositoryQuotientAudit.original_cutoff_frequency_box hu₀ hu
    (numeratorRadius_pos s).le (le_refl r) (by omega : 1 ≤ j) hjk hcut
  have hcoeff := numerator_log_coeff_eq_original hs hjk
  rw [hcoeff]
  simp_rw [poisson_read] at h
  have htail : -u/2 = -(first:ℝ)/4 := by dsimp only [u]; ring
  rw [htail, div_eq_mul_one_div] at h
  simpa only [u,r,F,neg_div,Nat.add_comm] using h

/-- The original contour has a strict radial budget at every intermediate
wide-aspect old row and every admissible height. The certificate uses the
actual cutoff-logarithm coefficients and the old exponent n. -/
theorem actualIntermediateTwoCircleBudget {n k : ℕ} {s : ℝ}
    (hk : 8 ≤ k) (hnlo : 1000 ≤ n) (hnhi : n < 10000) (haspect : 20*k ≤ n)
    (hs : 0 ≤ s) (hphase : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2) :
    TwoCircleBudget n k s (numeratorRadius s)
      (radialAmplitudeCost k (fun j => ‖numeratorLogSeries s j‖)) :=
  HeightBudget.actual (AllHeights.budget checkedFrequencies) hk hnlo hnhi haspect hs hphase

#print axioms actualIntermediateTwoCircleBudget
end OpenMathResearch.LongCycleExcedances.RationalAmplitude

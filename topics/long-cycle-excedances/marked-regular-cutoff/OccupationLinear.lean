import OccupationBin
import OccupationStar
import WeightedOccupation

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset Polynomial CycleProbability

theorem occupation_small_bin {k N b : ℕ} (hk : 0 < k) (hb : b < 4) (C z : ℝ) (a q : ℤ) :
    (forgetDegree (literalMarkedPrimitive k N C z a q)).coeff b=0 := by
  simp only [literalMarkedPrimitive,coeff_forgetDegree_markDegreeBin,←sum_filter]
  change (∑ s ∈ primitiveDegrees k N b, _) = 0
  rw [primitiveDegrees_below_four hk hb,sum_empty]

def occupationStar (e K : ℕ) (u x g : ℝ) (a : ℤ) : ℝ :=
  (∑ q ∈ (signedHead 15).erase a,
    occupationKernel e u x g (primitiveOddNumber q) / |primitiveOddNumber q-primitiveOddNumber a|) +
    (2*33^3*occupationKernel e u x (1-1/(K:ℝ)) 33)/2

/-- The physical star, with its finite head depending on the distinguished
pole, dominates the cost of any subset of the other poles. -/
theorem occupation_star_bound {e K : ℕ} (he : 3 ≤ e) (hK : 1 ≤ K) {u x g : ℝ}
    (hu : 0 ≤ u) (hx : 0 < x) (hg : 1-1/(K:ℝ) ≤ g)
    (guard : 1 ≤ u*(1-1/(K:ℝ))/(2*(e:ℝ)*x)*(33^2+1))
    (a : ℤ) (S : Finset ℤ) (ha : a ∉ S) :
    (∑ q ∈ S, occupationKernel e u x g (primitiveOddNumber q) /
      |primitiveOddNumber q-primitiveOddNumber a|) ≤ occupationStar e K u x g a := by
  have hKR : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hg₀ : 0 ≤ 1-1/(K:ℝ) := sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le zero_lt_one hKR)).mpr hKR)
  have h := occupation_finite_star S (signedHead 15) a
    (fun q => occupationKernel e u x g (primitiveOddNumber q))
    (fun q => occupationKernel e u x (1-1/(K:ℝ)) (primitiveOddNumber q))
    (occupation_kernel_nonnegative hu hx (hg₀.trans hg))
    (occupation_kernel_decreasing hu hx hg₀ hg) (occupation_physical_tail he hu hx hg₀ guard)
  simpa only [erase_eq_of_notMem ha,occupationStar] using h

/-- A common table can be used for every subset of a centered pole window,
in particular after deleting a single factor of specified degree. -/
theorem occupation_linear_table {n k K N e M G : ℕ} (he : 3 ≤ e) (hK : 2 ≤ K)
    (heK : 2*e+1 ≤ K) (hKk : K ≤ k) {u x A θ : ℝ} (hx : 0 < x)
    (hu : 0 ≤ u) (hS : 0 < sin θ) (hload : u ≤ (n:ℝ)*sin θ^2)
    (hsize : (n:ℝ) ≤ x*(k:ℝ)) (hA : 0 < A) (hc : A ≤ (k:ℝ)*sin θ)
    (guard : 1 ≤ u*(1-1/(K:ℝ))/(2*(e:ℝ)*x)*(33^2+1))
    (a : ℤ) (l : ℕ → ℕ)
    (hround : ∀ b, 4 ≤ b → b ≤ M → checkerDegreeMass K b*
      occupationStar e K u x (checkerDegreeFloor b-1/(K:ℝ)) a/A ≤ (l b:ℝ)/G)
    (S : Finset ℤ) (ha : a ∉ S) (b : ℕ) (hbm : b ≤ M) :
    (binLinear S (fun q => forgetDegree (literalMarkedPrimitive k N (cos θ) (sin θ) a q))).coeff b ≤
      (l b:ℝ)/G := by
  rw [binLinear,finsetSum_coeff]
  by_cases hb : 4 ≤ b
  · let g := checkerDegreeFloor b-1/(K:ℝ)
    let w (q : ℤ) := occupationKernel e u x g (primitiveOddNumber q) / |primitiveOddNumber q-primitiveOddNumber a|
    have hg : 1 ≤ checkerDegreeFloor b := by
      by_cases h : b=4
      · simp [checkerDegreeFloor,h]
      · simp only [checkerDegreeFloor,if_neg h]
        have h4 : (4:ℝ) ≤ ((b-1:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ b-1 by omega)
        linarith only [h4]
    have hstar := occupation_star_bound he (by omega : 1 ≤ K) hu hx
      (sub_le_sub_right hg (1/(K:ℝ))) guard a S ha
    have hmass := primitive_checker_numerator_inputs (originalProbability_spec (by omega : 2 ≤ k)) (by omega : 2 ≤ k)
    obtain ⟨_,h₁,h₂,h₃,h₄⟩ := hmass
    have hn := primitive_all_checker_bin_mass (N:=N) (i:=b) hK hKk
      (CycleProbability.numeratorDiff k (originalProbability k)) h₁ h₂ h₃ h₄
    have hp : 0 ≤ checkerDegreeMass K b :=
      le_trans (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => abs_nonneg _))) hn
    calc
      _ ≤ ∑ q ∈ S, checkerDegreeMass K b*w q/A := sum_le_sum (fun q _ =>
        original_occupation_bin (by omega : 0 < e) hK heK hKk hb hx hu hS hload hsize hA hc q a)
      _ = checkerDegreeMass K b*(∑ q ∈ S,w q)/A := by rw [←sum_div,←mul_sum]
      _ ≤ checkerDegreeMass K b*occupationStar e K u x g a/A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstar hp) hA.le
      _ ≤ _ := hround b hb hbm
  · simp only [occupation_small_bin (by omega : 0 < k) (by omega : b < 4),sum_const_zero]
    positivity

#print axioms occupation_star_bound
#print axioms occupation_linear_table
end OpenMathResearch.LongCycleExcedances

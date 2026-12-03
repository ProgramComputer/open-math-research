import OccupationHead
import OccupationUniform

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset Polynomial CycleProbability

/-- All degrees at an omitted center use the minimum-length radial kernel.
This bound is multiplied by the exponentially bounded full positive product. -/
theorem occupation_omitted_row {k n e : ℕ} (hk : 9 ≤ k) (he : 0 < e) (hek : 2*e ≤ k)
    {u x A θ E : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (hS : 0 < sin θ) (hload : u ≤ (n:ℝ)*sin θ^2)
    (hX : (n:ℝ) ≤ x*k) (hA : 0 < A) (hAs : A ≤ (k:ℝ)*sin θ)
    (P : Finset ℤ) (a : ℤ)
    (hE : (forgetDegree (markedAbsoluteProduct (P.erase a) k (n+1) (occupiedPrimitive k (cos θ) (sin θ) a))).eval 1 ≤ E) :
    let W := occupationKernel e u x 1 (primitiveOddNumber a)
    occupationOldCost k n θ P a ≤ |primitiveOddNumber a| * W*E ∧
      occupationJumpCost k n θ P a ≤ W/A*E := by
  let W := occupationKernel e u x 1 (primitiveOddNumber a)
  let d := originalProbability k
  let mass (t : ℕ) := ‖occupiedCoeffAt k t θ P a‖
  have hW : 0 ≤ W := occupation_kernel_nonnegative hu hx zero_le_one a
  have hd := originalProbability_spec (by omega : 2 ≤ k)
  have hM : (∑ t ∈ range (n+2),mass t) ≤ E := by
    have h := (occupied_coefficient_tilt hd (by omega) P (cos θ) (sin θ) a (n+1) (base:=1) le_rfl).trans hE
    simpa only [one_pow,one_mul,mass,occupiedCoeffAt] using h
  have hrad (t : ℕ) (ht : k < n+1-t) : ‖primitiveAngularPole a θ‖^(n+1-t) ≤ W :=
    occupation_kernel_of_ratio he (by omega) hx hu zero_le_one hS hload hX
      (by simpa only [one_mul] using (Nat.cast_le.mpr ht.le : (k:ℝ) ≤ ((n+1-t:ℕ):ℝ))) a
  have hval (t : ℕ) : scaledPoleValueTerm k n t d θ a ≤ |primitiveOddNumber a| * W := by
    by_cases h : k ≤ n-t
    · have hp := occupation_old_probability hd (by omega : 0 < k) h zero_lt_one
        (by simpa only [one_mul] using (Nat.cast_le.mpr h : (k:ℝ) ≤ ((n-t:ℕ):ℝ)))
        (fun r hr => (occupation_upper61 hk hr).trans (by norm_num : (61/100:ℝ) ≤ 1))
      have hD := occupation_value_cap d hS a hp (hrad t (by omega))
      simpa only [div_one,max_self,one_mul] using hD
    · simp only [scaledPoleValueTerm,cutoffWeight,if_neg h,Complex.ofReal_zero,mul_zero,zero_mul,norm_zero]
      exact mul_nonneg (abs_nonneg _) hW
  have hreg (t : ℕ) : scaledRegularTerm k n t d θ a ≤ W/A := by
    have hp (ht : k < n+1-t) : (k:ℝ)^2*|numeratorDiff k d (n+1-t)| ≤ 1 := by
      have hr : (1:ℝ)*(k:ℝ) ≤ ((n+1-t:ℕ):ℝ) := by rw [one_mul]; exact_mod_cast ht.le
      simpa only [div_one] using occupation_regular_reciprocal hd (by omega) ht zero_lt_one hr
    have h := occupation_jump_cap (n:=n) (t:=t) (by omega : 0 < k) d hS a zero_le_one hW hA hAs hp (hrad t)
    simpa only [one_mul] using h
  have bound (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ t, f t ≤ B) :
      (∑ t ∈ range (n+2), f t*mass t) ≤ B*E := by
    apply (sum_le_sum (g:=fun t => B*mass t) (fun t _ => mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))).trans
    rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hM hB
  exact ⟨bound _ _ (mul_nonneg (abs_nonneg _) hW) hval,bound _ _ (div_nonneg hW hA.le) hreg⟩

#print axioms occupation_omitted_row
end OpenMathResearch.LongCycleExcedances

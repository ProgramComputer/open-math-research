import OccupationAtomCost
import OccupationUniform
import OriginalMarkedMass

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset Polynomial CycleProbability

/-- A constant cost on each bin can be charged to the evaluation of the
full nonnegative product. It applies to the product with any marked pole deleted. -/
theorem occupation_flat_weight {ι : Type*} (S : Finset ι) {k : ℕ} (hk : 0 < k)
    (N : ℕ) (F : ι → PowerSeries ℂ) (w : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ t ≤ N, w t ≤ B) :
    let P := markedAbsoluteProduct S k N F
    (∑ t ∈ range (N+1), w t*(P.eval 1).coeff t) ≤ B*(forgetDegree P).eval 1 := by
  let P := markedAbsoluteProduct S k N F
  obtain ⟨hp,_⟩ := marked_product_geometry S hk N (fun q t => ‖PowerSeries.coeff t (F q)‖)
    (fun _ _ _ => norm_nonneg _)
  apply (weighted_marked_cost P N w (fun _ => B) hp (fun _ => hB) (fun _ t ht _ => hw t ht)).trans_eq
  have hd : (forgetDegree P).natDegree ≤ P.natDegree := natDegree_map_le
  rw [←mul_sum,eval_eq_sum_range' (n:=P.natDegree+1) (Nat.lt_succ_of_le hd)]
  simp only [one_pow,mul_one]

/-- For a distinguished pole outside the retained head, use the uniform
product bound at each deletion and the unweighted star at its minimum length. -/
theorem occupation_uniform_mark {n k K e N : ℕ} (he : 3 ≤ e) (hK : 2 ≤ K)
    (heK : 2*e+1 ≤ K) (hKk : K ≤ k) {x u θ A J E : ℝ} (hx : 0 < x) (hu : 0 ≤ u)
    (hS : 0 < sin θ) (hload : u ≤ (n:ℝ)*sin θ^2) (hX : (n:ℝ) ≤ x*k)
    (hA : 0 < A) (hAs : A ≤ (k:ℝ)*sin θ) (hE : 0 ≤ E) (S : Finset ℤ) (a : ℤ)
    (hprod : ∀ q ∈ S, (forgetDegree (markedAbsoluteProduct (S.erase q) k N
      (occupiedPrimitive k (cos θ) (sin θ) a))).eval 1 ≤ E)
    (hstar : (∑ q ∈ S, occupationKernel e u x (1-1/(K:ℝ)) (primitiveOddNumber q) /
      |primitiveOddNumber q-primitiveOddNumber a|) ≤ J) :
    let f := occupiedPrimitive k (cos θ) (sin θ) a
    (1/sin θ)*‖PowerSeries.coeff N ((∏ q ∈ S, (1+f q))-∏ q ∈ S, cutoffAtomFactor k (f q))‖ ≤ J*E/A^2 := by
  let f := occupiedPrimitive k (cos θ) (sin θ) a
  let w (q : ℤ) (t : ℕ) := if k < N-t then ‖PowerSeries.coeff (N-t) (f q)‖ else 0
  let W (q : ℤ) := occupationKernel e u x (1-1/(K:ℝ)) (primitiveOddNumber q) /
    |primitiveOddNumber q-primitiveOddNumber a|
  have hk : 2 ≤ k := hK.trans hKk
  have hd := originalProbability_spec hk
  have hKinv : 1/(K:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < K by omega))).mpr
    (by exact_mod_cast (show 1 ≤ K by omega))
  have hn (q : ℤ) : 0 ≤ W q := div_nonneg (occupation_kernel_nonnegative hu hx (sub_nonneg.mpr hKinv) q)
    (abs_nonneg _)
  have hw (q : ℤ) (t : ℕ) : (1/sin θ)*w q t ≤ W q/A^2 := by
    by_cases h : k < N-t
    · have hdeg : (1:ℝ)*(k:ℝ) ≤ ((N-t:ℕ):ℝ) := by simpa only [one_mul] using (Nat.cast_le.mpr h.le : (k:ℝ) ≤ ((N-t:ℕ):ℝ))
      have hr := occupation_mark_radial (by omega : 0 < e) heK hKk hx hu hS hload hX (le_refl 1) hdeg q
      have hp := occupation_regular_reciprocal hd hk h zero_lt_one hdeg
      simp only [w,if_pos h,one_div_mul_eq_div]
      simpa only [div_one,one_mul] using occupation_forced_mark hd (by omega) h.le hS a q hA hAs hp hr
    · simp only [w,if_neg h,mul_zero]
      exact div_nonneg (hn q) (sq_nonneg _)
  have h := original_marked_residual_mass (N:=N) (n:=N) hk le_rfl hd S a (cos θ) (sin θ)
  apply (mul_le_mul_of_nonneg_left h (one_div_pos.mpr hS).le).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ S,(W q/A^2)*E := by
      apply sum_le_sum
      intro q hq
      rw [mul_sum]
      simp_rw [←mul_assoc]
      exact (occupation_flat_weight (S.erase q) (by omega : 0 < k) N f (fun t => (1/sin θ)*w q t)
        (div_nonneg (hn q) (sq_nonneg _)) (fun t _ => hw q t)).trans
        (mul_le_mul_of_nonneg_left (hprod q hq) (div_nonneg (hn q) (sq_nonneg _)))
    _ = (∑ q ∈ S,W q)*E/A^2 := by rw [←sum_mul,←sum_div]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hstar hE) (sq_nonneg _)

#print axioms occupation_flat_weight
#print axioms occupation_uniform_mark
end OpenMathResearch.LongCycleExcedances

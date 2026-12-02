import OccupationMarkedBin

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability

/-- A single star suffices for all possible marks in a bin even though
deleting the marked factor gives a different product at each pole. -/
theorem occupation_marked_star_cost {n k K e M G : ℕ} (he : 3 ≤ e) (hK : 2 ≤ K)
    (heK : 2*e+1 ≤ K) (hKk : K ≤ k) (hkn : k ≤ n+1) {x l u θ A : ℝ}
    (hx : 0 < x) (hu : 0 ≤ u) (hS : 0 < sin θ) (hload : u ≤ (n:ℝ)*sin θ^2)
    (hl : l*(k:ℝ) ≤ n) (hX : (n:ℝ) ≤ x*(k:ℝ)) (hA : 0 < A) (hAs : A ≤ (k:ℝ)*sin θ)
    (guard : 1 ≤ u*(1-1/(K:ℝ))/(2*(e:ℝ)*x)*(33^2+1))
    (hM : ⌊5*(x-2+1/(K:ℝ))⌋₊ ≤ M)
    (a : ℤ) (S : Finset ℤ) (ha : a ∉ S)
    (table : OccupationTable k (n+1-k) M G (cos θ) (sin θ) a S) :
    let f := occupiedPrimitive k (cos θ) (sin θ) a
    let g (b : ℕ) := occupationLength (l-1) b
    (1/sin θ)*‖PowerSeries.coeff (n+1-k) ((∏ q ∈ S, (1+f q))-∏ q ∈ S, cutoffAtomFactor k (f q))‖ ≤
      ∑ b ∈ range (M+1), (if b ≤ ⌊5*(x-2+1/(K:ℝ))⌋₊ then
        occupationRegWeight (g b)*occupationStar e K u x (g b-1/(K:ℝ)) a/A^2 else 0)*
          ((table.coeff b:ℝ)/G) := by
  let g (b : ℕ) := occupationLength (l-1) b
  let J := ⌊5*(x-2+1/(K:ℝ))⌋₊
  let W (q : ℤ) (b : ℕ) := occupationKernel e u x (g b-1/(K:ℝ)) (primitiveOddNumber q) /
    |primitiveOddNumber q-primitiveOddNumber a|
  let B (q : ℤ) (b : ℕ) := if b ≤ J then occupationRegWeight (g b)*W q b/A^2 else 0
  have hKinv : 1/(K:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < K by omega))).mpr
    (by exact_mod_cast (show 1 ≤ K by omega))
  have hB (q : ℤ) (_ : q ∈ S) (b : ℕ) : 0 ≤ B q b := by
    dsimp only [B,W]
    split
    · exact div_nonneg (mul_nonneg (occupation_regular_weight_pos (occupation_length_pos ..)).le
        (div_nonneg (occupation_kernel_nonnegative hu hx (sub_nonneg.mpr (hKinv.trans (le_max_left ..))) q)
          (abs_nonneg _))) (sq_nonneg _)
    · rfl
  apply (table.original_marked_cost (by omega) (one_div_pos.mpr hS).le B hB ?_).trans
  · apply sum_le_sum
    intro b _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change (∑ q ∈ S, B q b) ≤ if b ≤ J then occupationRegWeight (g b)*occupationStar e K u x (g b-1/(K:ℝ)) a/A^2 else 0
    by_cases hb : b ≤ J
    · simp only [B,if_pos hb,←sum_div,←mul_sum]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (occupation_star_bound he (by omega : 1 ≤ K) hu hx
        (sub_le_sub_right (show 1 ≤ g b from le_max_left ..) _) guard a S ha)
        (occupation_regular_weight_pos (occupation_length_pos ..)).le
    · simp only [B,if_neg hb,sum_const_zero,le_refl]
  · intro q _ b t _ ht hb
    have h := occupation_mark_cap (by omega : 0 < e) hK heK hKk hkn hx hu hS hload hl hX hA hAs ht hb a q
    by_cases hbM : b ≤ M
    · simpa only [if_pos hbM] using h
    · have hbJ : ¬b ≤ J := fun h' => hbM (h'.trans hM)
      dsimp only at h
      simpa only [if_neg hbM] using (h.trans_eq (if_neg hbJ))

#print axioms occupation_marked_star_cost
end OpenMathResearch.LongCycleExcedances

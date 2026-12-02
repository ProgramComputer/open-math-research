import ThreeCycleCosineFloor

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

/-- Lower bound for the entire sum of one-companion terms, priced with
its degree-dependent envelopes. Only the first degree pays the phase cost. -/
theorem three_cycle_weighted_sum (k N : ℕ) (hk : 0 < k) {θ : ℝ} (hS : 0 < sin θ)
    (x y t v : ℕ → ℝ)
    (hx : ∀ i ∈ range N, |x i-cos (((k+i:ℕ):ℝ)*θ)| ≤ t i)
    (hy : ∀ i ∈ range N, |y i-cos (((k+i:ℕ):ℝ)*θ)| ≤ v i) :
    3/5*((∑ i ∈ range N, 1/((k+i:ℕ):ℝ))-1/((k:ℝ)*sin θ)) -
      (∑ i ∈ range N, (5/4)/((k+i:ℕ):ℝ)*(t i^2+v i^2+2/5*t i*v i)) ≤
        ∑ i ∈ range N, (2/((k+i:ℕ):ℝ))*x i*y i := by
  let w (j : ℕ) := 1/((max 1 j:ℕ):ℝ)
  have wp (j) : 0 ≤ w j := by dsimp only [w]; positivity
  have dec (j) : w (j+1) ≤ w j := by
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < max 1 j by omega)
    · exact_mod_cast (show max 1 j ≤ max 1 (j+1) by omega)
  have idw (j : ℕ) : w (k+j)=1/((k+j:ℕ):ℝ) := by
    unfold w
    rw [max_eq_right (by omega : 1 ≤ k+j)]
  have ws : w k=1/(k:ℝ) := by simpa only [Nat.add_zero] using idw 0
  have floor := weighted_cosine_floor w wp dec k N hS
  simp only [ws,idw] at floor
  have bound := mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 3/5)
  let f (i : ℕ) := 2/((k+i:ℕ):ℝ)*x i*y i
  let c2 (i : ℕ) := 2*(1/((k+i:ℕ):ℝ))*cos (((k+i:ℕ):ℝ)*θ)^2
  let cost (i : ℕ) := (5/4)/((k+i:ℕ):ℝ)*(t i^2+v i^2+2/5*t i*v i)
  have low : 3/5*(∑ i ∈ range N, c2 i)-(∑ i ∈ range N, cost i) ≤ ∑ i ∈ range N, f i := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have t := mul_le_mul_of_nonneg_left (companion_kept_square (hx i hi) (hy i hi)) (wp (k+i))
    rw [idw] at t
    dsimp only [c2,cost,f]
    convert t using 1 <;> ring
  have hid : 1/(k:ℝ)/sin θ = 1/((k:ℝ)*sin θ) := by rw [div_div]
  rw [hid] at bound
  exact (sub_le_sub_right bound _).trans low

#print axioms three_cycle_weighted_sum
end OpenMathResearch.LongCycleExcedances

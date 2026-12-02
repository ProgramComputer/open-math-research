import IntermediatePolePrefix

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real
open private pole_norm_sq from NumeratorOddPoleMoment

private theorem normalizedOdd_nonneg (s : ℝ) (i : ℕ) : 0 ≤ normalizedOddRadius s i :=
  div_nonneg (numeratorRadius_pos s).le (norm_nonneg _)

private theorem normalizedOdd_den_lower (s : ℝ) (i : ℕ) :
    (2*(i:ℝ)+1)*π ≤ ‖numeratorPole s i‖ := by
  have h := pole_norm_sq s (i:ℤ)
  push_cast at h
  exact le_of_sq_le_sq (by nlinarith only [h,sq_nonneg s]) (norm_nonneg _)

private theorem normalizedOdd_anti (s : ℝ) : Antitone (normalizedOddRadius s) := by
  intro i m h
  have hi := pole_norm_sq s (i:ℤ)
  have hm := pole_norm_sq s (m:ℤ)
  push_cast at hi hm
  have hR : (i:ℝ) ≤ m := by exact_mod_cast h
  have hodd : (2*(i:ℝ)+1)*π ≤ (2*(m:ℝ)+1)*π :=
    mul_le_mul_of_nonneg_right (by linarith) pi_pos.le
  have hden : ‖numeratorPole s (i:ℤ)‖ ≤ ‖numeratorPole s (m:ℤ)‖ :=
    le_of_sq_le_sq (by linarith only [hi,hm,pow_le_pow_left₀ (by positivity) hodd 2]) (norm_nonneg _)
  have pos := (show 0 < (2*(i:ℝ)+1)*π by positivity).trans_le (normalizedOdd_den_lower s i)
  exact div_le_div_of_nonneg_left (numeratorRadius_pos s).le pos hden

/-- The sixteen positive odd poles and a telescoping squared tail bound the
actual normalized logarithmic coefficient, for every real height and degree. -/
theorem numerator_log_lattice_rectangle (s : ℝ) {j : ℕ} (hj : 2 ≤ j)
    (rho : ℕ → ℝ) (major : ∀ i < 16, normalizedOddRadius s i ≤ rho i) :
    ‖numeratorLogSeries s j‖ ≤ (2/(j:ℝ))*
      ((∑ i ∈ range 16, rho i ^ j) + (numeratorRadius s/π)^2 / 62 * rho 15^(j-2)) := by
  let A := (numeratorRadius s/π)^2 * rho 15^(j-2)
  let f (i : ℕ) := normalizedOddRadius s i ^ j
  have hq := major 15 (by decide)
  have hq0 := (normalizedOdd_nonneg s 15).trans hq
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have bound (i : ℕ) : f (i+16) ≤ A * (1 / (2*(i:ℝ)+33)^2) := by
    let t := normalizedOddRadius s (i+16)
    have ht0 : 0 ≤ t := normalizedOdd_nonneg _ _
    have ht : t ≤ rho 15 := ((normalizedOdd_anti s) (show (15 : ℕ) ≤ i + 16 by omega)).trans hq
    have odd : 0 < (2*(i:ℝ)+33)*π := by positivity
    have den : (2*(i:ℝ)+33)*π ≤ ‖numeratorPole s ((i+16:ℕ):ℤ)‖ := by
      calc
        _ = (2*((i+16:ℕ):ℝ)+1)*π := by push_cast; ring
        _ ≤ _ := normalizedOdd_den_lower s (i+16)
    have hbase : t ≤ numeratorRadius s / ((2*(i:ℝ)+33)*π) :=
      div_le_div_of_nonneg_left (numeratorRadius_pos s).le odd den
    have hb := mul_le_mul (pow_le_pow_left₀ ht0 hbase 2) (pow_le_pow_left₀ ht0 ht (j-2))
      (pow_nonneg ht0 _) (sq_nonneg _)
    change t^j ≤ _
    rw [show t^j = t^2 * t^(j-2) by rw [←pow_add]; congr 1; omega]
    apply hb.trans_eq
    dsimp only [A]
    field_simp
  have htail : ∑' i, f (i+16) ≤ A/62 := by
    apply Real.tsum_le_of_sum_range_le (fun i => pow_nonneg (normalizedOdd_nonneg _ _) _)
    intro N
    have h := sum_le_sum (fun i (_ : i∈range N) => bound i)
    rw [←mul_sum] at h
    have hs := odd_square_tail_sixteen N
    have h' : (∑ i ∈ range N, 1/((2:ℝ)*i+33)^2) ≤ 1/62 := by
      have hpos : 0 ≤ 1/(2*(2*(N:ℝ)+31)) := by positivity
      linarith
    exact h.trans ((mul_le_mul_of_nonneg_left h' hA).trans_eq (by ring))
  have hsum : Summable f :=
    (numerator_actual_pole_moment s hj).1.comp_injective Int.ofNat_injective
  have hp : (∑ i ∈ range 16, f i) ≤ ∑ i ∈ range 16, rho i^j :=
    sum_le_sum (fun i hi => pow_le_pow_left₀ (normalizedOdd_nonneg s i) (major i (mem_range.mp hi)) j)
  have hsplit := hsum.sum_add_tsum_nat_add 16
  have H : (∑' i, f i) ≤ (∑ i ∈ range 16, rho i^j) + A/62 := by
    rw [←hsplit]; exact add_le_add hp htail
  apply (numerator_log_odd_half_bound s hj).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤2))
    (Nat.cast_nonneg j)).trans_eq
  dsimp only [A]
  ring

#print axioms numerator_log_lattice_rectangle
end OpenMathResearch.LongCycleExcedances

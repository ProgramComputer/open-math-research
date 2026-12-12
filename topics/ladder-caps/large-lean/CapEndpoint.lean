import CapEndpointChecks

noncomputable section

namespace CapRationalEndpoint

open CapRootProduct
open CapScalarChecks (middleExponent lastExponent rightExponent)

private theorem boundary_nonneg : 0 ≤ boundary := by
  unfold boundary up down C_three C_third C_two C_half C_four C_quarter
  positivity

private theorem growth_nonneg : 0 ≤ growth := by
  unfold growth up down L_three L_third L_two L_half L_four L_quarter
  positivity

set_option maxRecDepth 10000 in
private theorem product_lt_one {n : ℕ} (hn : 107 ≤ n) : boundary * growth^n < 1 := by
  have h49 : (979/1000 : ℝ) ^ 20 ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  calc
    boundary * growth^n ≤ (2 : ℝ)^boundaryCoefficientExponent.val * ((979/1000 : ℝ)^20)^n :=
      mul_le_mul boundary_lt.le (pow_le_pow_left₀ growth_nonneg growth_lt.le _)
        (pow_nonneg growth_nonneg _) (by positivity)
    _ ≤ (2 : ℝ)^boundaryCoefficientExponent.val * ((979/1000 : ℝ)^20)^107 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) h49 hn) (by positivity)
    _ < 1 := by
      rw [← pow_mul, show 20 * 107 = closingExponent.val by rw [closingExponent.property]]
      exact closing_lt

private theorem organize_rhs (U V S T k : ℝ) (n : ℕ)
    (hS : S ≠ 0) (hT : T ≠ 0) (hk : k ≠ 0) :
    (k^n / 4)^20 * (S * T^n) *
        ((U / (4^boundaryExponent.val * S)) * (V / (k^20 * T))^n) =
      U * (V^n / 4^growthExponent.val) := by
  rw [div_pow, div_pow]
  have hexp : growthExponent.val = 20 + boundaryExponent.val := by
    rw [growthExponent.property, boundaryExponent.property]
  have h4 : (4 : ℝ)^growthExponent.val = 4^20 * 4^boundaryExponent.val := by
    rw [hexp, pow_add]
  rw [mul_pow, ← pow_mul k, ← pow_mul k, Nat.mul_comm 20 n, h4]
  field_simp

private theorem up_rates (a b c d : ℝ) (n : ℕ) :
    up (a*c^n) (b*d^n) = up a b * (up c d)^n := by
  unfold up
  simp only [mul_pow, ← pow_mul]
  rw [Nat.mul_comm n rightExponent.val]
  ac_rfl

private theorem down_rates (a b c d l m r s : ℝ) (n : ℕ) :
    down (a*l^n) (b*m^n) (c*r^n) (d*s^n) =
      down a b c d * (down l m r s)^n := by
  unfold down
  simp only [mul_pow, ← pow_mul]
  rw [Nat.mul_comm n middleExponent.val, Nat.mul_comm n lastExponent.val]
  ac_rfl

private theorem up_mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) : up a b ≤ up c d :=
  pow_le_pow_left₀ (mul_nonneg ha hb) (mul_le_mul hac hbd hb (ha.trans hac)) _

private theorem down_mono {a b c d k l m n : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hak : a ≤ k) (hbl : b ≤ l) (hcm : c ≤ m) (hdn : d ≤ n) :
    down a b c d ≤ down k l m n :=
  mul_le_mul
    (pow_le_pow_left₀ (mul_nonneg ha hb) (mul_le_mul hak hbl hb (ha.trans hak)) _)
    (pow_le_pow_left₀ (mul_nonneg hc hd) (mul_le_mul hcm hdn hd (hc.trans hcm)) _)
    (pow_nonneg (mul_nonneg hc hd) _)
    (pow_nonneg (mul_nonneg (ha.trans hak) (hb.trans hbl)) _)

open Polynomial

/-- A split, degree-`n` row with negative roots and the six specified positive
evaluation bounds must satisfy the desired upper bound at `-1`. -/
theorem endpoint_of_evaluations {p : ℝ[X]} (hs : p.Splits)
    (hnegative : ∀ r ∈ p.roots, r < 0)
    (hn : 107 ≤ p.natDegree) (hv : ∀ t : ℝ, 0 < t → 0 < p.eval t)
    (h_one : p.eval 1 ≤ 8^p.natDegree/4)
    (h_two : C_two*L_two^p.natDegree ≤ p.eval 2)
    (h_half : C_half*L_half^p.natDegree ≤ p.eval (1/2))
    (h_three : p.eval 3 ≤ C_three*L_three^p.natDegree)
    (h_third : p.eval (1/3) ≤ C_third*L_third^p.natDegree)
    (h_four : C_four*L_four^p.natDegree ≤ p.eval 4)
    (h_quarter : C_quarter*L_quarter^p.natDegree ≤ p.eval (1/4)) :
    |p.eval (-1)| ≤ (37/10 : ℝ)^p.natDegree / 4 := by
  generalize hdegree : p.natDegree = n at *
  let cn := down C_two C_half C_four C_quarter
  let ln := down L_two L_half L_four L_quarter
  have hcn : 0 < cn := by
    unfold cn down C_two C_half C_four C_quarter
    positivity
  have hln : 0 < ln := by
    unfold ln down L_two L_half L_four L_quarter
    positivity
  have hup := up_mono (hv 3 (by norm_num)).le (hv (1/3) (by norm_num)).le h_three h_third
  rw [up_rates] at hup
  have hdown := down_mono
    (show 0 ≤ C_two * L_two^n by unfold C_two L_two; positivity)
    (show 0 ≤ C_half * L_half^n by unfold C_half L_half; positivity)
    (show 0 ≤ C_four * L_four^n by unfold C_four L_four; positivity)
    (show 0 ≤ C_quarter * L_quarter^n by unfold C_quarter L_quarter; positivity)
    h_two h_half h_four h_quarter
  rw [down_rates] at hdown
  have hroot := polynomial_obstruction CapScalarMajorant.scalar_majorant hs hnegative (hv 1 (by norm_num))
  simp only [evaluationPair, show (2:ℝ)⁻¹ = 1/2 by norm_num,
    show (3:ℝ)⁻¹ = 1/3 by norm_num, show (4:ℝ)⁻¹ = 1/4 by norm_num,
    hdegree] at hroot
  rw [← middleExponent.property, ← lastExponent.property, ← rightExponent.property,
      ← growthExponent.property] at hroot
  have hp1 : 0 ≤ (p.eval (-1))^20 := by positivity
  have hraw :
      p.eval (-1)^20 * (cn * ln^n) ≤
        (8^n/4)^growthExponent.val * ((69/50 : ℝ)^(20*n) *
          (up C_three C_third * (up L_three L_third)^n)) := by
    calc
      _ ≤ p.eval (-1)^20 * down (p.eval 2) (p.eval (1/2)) (p.eval 4) (p.eval (1/4)) :=
        mul_le_mul_of_nonneg_left hdown hp1
      _ ≤ p.eval 1 ^ growthExponent.val * ((69/50 : ℝ)^(20*n) * up (p.eval 3) (p.eval (1/3))) := by
        simpa only [up, down, mul_assoc] using hroot
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (hv 1 (by norm_num)).le h_one _)
        (mul_le_mul_of_nonneg_left hup (by positivity))
        (mul_nonneg (by positivity)
          (pow_nonneg (mul_nonneg (hv 3 (by norm_num)).le (hv (1/3) (by norm_num)).le) _))
        (by positivity)
  have hcalc :
      (8^n/4 : ℝ)^growthExponent.val * ((69/50 : ℝ)^(20*n) *
          (up C_three C_third * (up L_three L_third)^n)) =
      ((37/10 : ℝ)^n / 4)^20 * (cn * ln^n) * (boundary * growth^n) := by
    unfold boundary growth
    rw [organize_rhs _ _ cn ln (37/10) n hcn.ne' hln.ne' (by norm_num)]
    simp only [div_pow, mul_pow, ← pow_mul]
    rw [Nat.mul_comm n growthExponent.val]
    rw [div_mul_eq_mul_div, ← mul_div_assoc (up C_three C_third)]
    congr 1
    have reorder (a b c d : ℝ) : a * (b * (c * d)) = c * (b * a * d) := by ring
    exact reorder _ _ _ _
  rw [hcalc] at hraw
  have hprod : 0 < cn * ln^n := mul_pos hcn (pow_pos hln _)
  have hpow : p.eval (-1)^20 ≤ ((37/10 : ℝ)^n/4)^20 := by
    apply (mul_le_mul_iff_left₀ hprod).mp
    exact hraw.trans (mul_le_of_le_one_right
      (mul_nonneg (pow_nonneg (div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) _)
        hprod.le) (product_lt_one hn).le)
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 20 ≠ 0)).mp
  simpa only [(show Even 20 by decide).pow_abs] using hpow

#print axioms endpoint_of_evaluations

end CapRationalEndpoint

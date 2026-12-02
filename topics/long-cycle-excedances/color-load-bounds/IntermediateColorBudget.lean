import LoadEnvelope

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- Above the indicated mean per color, the marked short-orbit error is
maximized at the smallest permitted value of the scaled cutoff. -/
theorem intermediate_short_orbit_bound {a μ M : ℝ}
    (ha : 3/2 ≤ a) (hM : 20 ≤ M) (hm : M ≤ μ) :
    (2/3:ℝ)*a^2*exp (-(a*μ/15)) ≤ (3/2)*exp (-(M/10)) := by
  let w := (2/3:ℝ)*a-1
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hw : 0 ≤ w := by dsimp [w]; linarith only [ha]
  have e := pow_le_pow_left₀ (by linarith only [hw] : 0 ≤ w+1) (add_one_le_exp w) 2
  rw [← exp_nat_mul] at e
  have arg : (2:ℝ)*w ≤ a*μ/15 - M/10 := by
    dsimp only [w]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hM),
      mul_nonneg ha0 (sub_nonneg.mpr hm)]
  have e' : (w+1)^2 ≤ exp (a*μ/15-M/10) := e.trans (exp_le_exp.mpr arg)
  calc
    _ = (3/2:ℝ)*(w+1)^2*exp (-(a*μ/15)) := by dsimp only [w]; ring
    _ ≤ (3/2:ℝ)*exp (a*μ/15-M/10)*exp (-(a*μ/15)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e' (by norm_num)) (exp_pos _).le
    _ = _ := by rw [mul_assoc, ←exp_add]; congr 2; ring

private theorem exp_floor (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (27/10:ℝ)^m*(1+s) ≤ exp ((m:ℝ)+s) := by
  have h1 : (27/10:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have em : exp (m:ℝ) = exp 1^m := by
    simpa only [mul_one] using (exp_nat_mul 1 m)
  rw [exp_add, em]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 m)
    (by linarith only [add_one_le_exp s]) (by linarith only [hs]) (by positivity)

theorem intermediate_short_orbit_two_budgets {a μ : ℝ} (ha : 3/2 ≤ a) :
    (52 ≤ μ → (2/3:ℝ)*a^2*exp (-(a*μ/15)) ≤ 9/1000) ∧
    (45 ≤ μ → (2/3:ℝ)*a^2*exp (-(a*μ/15)) ≤ 1/50) := by
  constructor
  · intro hm
    apply (intermediate_short_orbit_bound ha (by norm_num : (20:ℝ) ≤ 52) hm).trans
    rw [exp_neg, ←div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).2
    have e := exp_floor 5 (by norm_num : (0:ℝ) ≤ 1/5)
    norm_num at e ⊢
    linarith only [e]
  · intro hm
    apply (intermediate_short_orbit_bound ha (by norm_num : (20:ℝ) ≤ 45) hm).trans
    rw [exp_neg, ←div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).2
    have e := exp_floor 4 (by norm_num : (0:ℝ) ≤ 1/2)
    norm_num at e ⊢
    linarith only [e]

#print axioms intermediate_short_orbit_bound
#print axioms intermediate_short_orbit_two_budgets
end OpenMathResearch.LongCycleExcedances

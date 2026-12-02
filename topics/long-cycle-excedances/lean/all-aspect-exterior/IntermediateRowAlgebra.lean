import IntermediateSignedWindow

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Polynomial

def windowAlpha (P : ℝ[X]) (n p : ℕ) : ℝ := P.coeff p/(p:ℝ)^n

def windowDelta (P Q : ℝ[X]) (n p : ℕ) : ℝ :=
  (p:ℝ)*(windowAlpha Q (n+1) p-windowAlpha P n p)

theorem window_alpha_scale (P : ℝ[X]) (n : ℕ) {p : ℕ} (hp : 0 < p) :
    (p:ℝ)^n*windowAlpha P n p=P.coeff p := by
  unfold windowAlpha
  exact mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne'))

/-- Old and shifted successor coefficients from the normalized increment,
at the same rank and with any positive central reference coefficient. -/
theorem window_coefficients_at_rank (P Q : ℝ[X]) (n h : ℕ) {p : ℕ} (hp : 0 < p)
    {b : ℝ} (hb : 0 < b) :
    P.coeff p = ((p:ℝ)^n*b)*(windowAlpha P n p/b) ∧
    (Q-C (h:ℝ)*P).coeff p = ((p:ℝ)^n*b)*
      (((p:ℝ)-h)*(windowAlpha P n p/b)+windowDelta P Q n p/b) := by
  have old := window_alpha_scale P n hp
  have newrow := window_alpha_scale Q (n+1) hp
  rw [pow_succ] at newrow
  constructor
  · rw [←old]
    field_simp
  · rw [coeff_sub,coeff_C_mul,←old,←newrow]
    unfold windowDelta
    field_simp
    ring

theorem window_balance (P : ℝ[X]) (n : ℕ) {h : ℕ} (hh : 0 < h)
    (hc : 0 < windowAlpha P n h) (hb : 0 < windowAlpha P n (h+1)) :
    let ρ := windowAlpha P n h/windowAlpha P n (h+1)
    let u := ρ*((h:ℝ)/((h:ℝ)+1))^n
    0 < P.coeff h ∧ 0 < u ∧ u*P.coeff (h+1)=P.coeff h := by
  have hpl : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hpr : (0:ℝ) < (h:ℝ)+1 := by positivity
  dsimp only
  refine ⟨(window_alpha_scale P n hh) ▸ (mul_pos (pow_pos hpl _) hc),by positivity,?_⟩
  rw [←window_alpha_scale P n (Nat.succ_pos h), ←window_alpha_scale P n hh, div_pow,
    Nat.cast_succ]
  field_simp

/-- The right-hand central coefficient is tested from below and the
left-hand one from above. These are the two directions used by the sign test. -/
theorem intermediate_shift_at_centers (P Q : ℝ[X]) (n : ℕ) {h : ℕ} (hh : 0 < h)
    {u budget : ℝ} (balance : u*P.coeff (h+1) = P.coeff h)
    (hc : 0 < windowAlpha P n h) (hb : 0 < windowAlpha P n (h+1))
    (old : windowDelta P Q n h/windowAlpha P n h < budget)
    (next : -(1/1000:ℝ) < windowDelta P Q n (h+1)/windowAlpha P n (h+1)) :
    (Q-C (h:ℝ)*P).coeff h ≤ budget*P.coeff h ∧
    (999/1000)*P.coeff h ≤ u*(Q-C (h:ℝ)*P).coeff (h+1) := by
  have ⟨_,a⟩ := window_coefficients_at_rank P Q n h hh hc
  have ⟨_,b⟩ := window_coefficients_at_rank P Q n h (Nat.succ_pos h) hb
  rw [window_alpha_scale P n hh,sub_self,zero_mul,zero_add] at a
  rw [window_alpha_scale P n (Nat.succ_pos h),div_self hb.ne',mul_one,Nat.cast_succ,add_sub_cancel_left] at b
  have cp : 0 ≤ P.coeff h := (window_alpha_scale P n hh) ▸ mul_nonneg (by positivity) hc.le
  constructor
  · rw [a, mul_comm]
    exact mul_le_mul_of_nonneg_right old.le cp
  · rw [b, ←mul_assoc, balance]
    have h : (999/1000:ℝ) ≤ 1 + windowDelta P Q n (h+1)/windowAlpha P n (h+1) := by
      linarith only [next]
    simpa only [mul_comm (999/1000:ℝ)] using mul_le_mul_of_nonneg_left h cp

/-- Any positive reference factor may be charged to the bare-power weight.
The absolute coefficient and the bare weight are evaluated at the same rank. -/
theorem window_transport_bound {coeff x ref v w a f s c y : ℝ}
    (h : coeff=(v*ref)*x) (hv : 0 ≤ v) (hr : 0 ≤ ref) (ha : 0 ≤ a)
    (bare : (v*ref)*w ≤ a*(f*s)) (charge : (f*|x|)*s ≤ c) (hy : y = a*c) :
    |coeff| * w ≤ y := by
  rw [h,abs_mul,abs_of_nonneg (mul_nonneg hv hr),hy]
  have h₁ := mul_le_mul_of_nonneg_right bare (abs_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_left charge ha
  linarith only [h₁,h₂]

#print axioms window_coefficients_at_rank
#print axioms intermediate_shift_at_centers
#print axioms window_balance
#print axioms window_transport_bound
end OpenMathResearch.LongCycleExcedances

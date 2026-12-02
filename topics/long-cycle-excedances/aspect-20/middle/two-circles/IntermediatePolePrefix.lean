import NumeratorOddPoleMoment
import Mathlib.Tactic
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real
open private pole_norm_sq pole_norm_on_half from NumeratorOddPoleMoment

def normalizedOddRadius (s : ℝ) (i : ℕ) : ℝ := numeratorRadius s / ‖numeratorPole s i‖

/-- For the true logarithm both signed halves have the same radial majorant. -/
theorem numerator_log_odd_half_bound (s : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    ‖numeratorLogSeries s j‖ ≤ 2*(∑' i, normalizedOddRadius s i ^ j)/(j:ℝ) := by
  let f : ℤ → ℂ := fun l => ((numeratorRadius s:ℂ)/numeratorPole s l)^j
  let w : ℤ → ℝ := fun l => (numeratorRadius s/‖numeratorPole s l‖)^j
  have hn (l : ℤ) : ‖f l‖ = w l := by
    simp [f,w,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (numeratorRadius_pos s)]
  have hw : Summable w := (numerator_actual_pole_moment s hj).1
  have hs : Summable (fun l => ‖f l‖) := by simp_rw [hn]; exact hw
  have hpos : Summable (fun i : ℕ => w i) := hw.comp_injective Int.ofNat_injective
  have he (i : ℕ) : w (-((i:ℤ)+1)) = w i := by
    dsimp only [w]; rw [show -((i:ℤ)+1) = -(i:ℤ)-1 by ring,pole_norm_on_half]
  have hneg : Summable (fun i : ℕ => w (-((i:ℤ)+1))) := by simp_rw [he]; exact hpos
  have h := norm_tsum_le_tsum_norm hs
  simp_rw [hn] at h
  rw [tsum_of_nat_of_neg_add_one hpos hneg] at h
  simp_rw [he] at h
  change ‖(if j=0 then _ else if j=1 then _ else -(∑' l, f l)/(j:ℂ))‖ ≤ _
  rw [if_neg (by omega),if_neg (by omega),norm_div,norm_neg,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg j)
  simpa only [two_mul,normalizedOddRadius,w] using h

/-- The remainder after the first sixteen positive poles is bounded by a
telescoping sum. The denominator 62 uses the last retained odd index 31. -/
theorem odd_square_tail_sixteen (N : ℕ) :
    ∑ i ∈ range N, 1/((2:ℝ)*i+33)^2 ≤ 1/62-1/(2*(2*(N:ℝ)+31)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    have h : 1/((2:ℝ)*N+33)^2 ≤
        1/(2*(2*(N:ℝ)+31))-1/(2*(2*(N:ℝ)+33)) := by
      field_simp
      nlinarith [show (0:ℝ) ≤ N by positivity]
    rw [show 2*((N:ℝ)+1)+31 = 2*N+33 by ring]
    linarith only [ih,h]

/-- An original first coefficient bound evaluated on a height rectangle. -/
theorem numerator_log_linear_rectangle {s R q : ℝ} (hr : numeratorRadius s ≤ R)
    (hq : exp (-s) ≤ q) : ‖numeratorLogSeries s 1‖ ≤ R*q/(1+q) := by
  have he := exp_pos (-s)
  have hq0 := he.trans_le hq
  have hz := numeratorRadius_pos s
  have hR := hz.trans_le hr
  simp only [numeratorLogSeries,one_ne_zero,if_false,if_true,Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_of_pos (div_pos hz (by positivity))]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hid : exp (-s)*exp s = 1 := by rw [←exp_add,neg_add_cancel,Real.exp_zero]
  have h1 : 1 ≤ q*exp s := hid ▸ mul_le_mul_of_nonneg_right hq (exp_pos s).le
  nlinarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 1+q),
    mul_le_mul_of_nonneg_left h1 hR.le]

#print axioms numerator_log_odd_half_bound
#print axioms odd_square_tail_sixteen
#print axioms numerator_log_linear_rectangle
end OpenMathResearch.LongCycleExcedances

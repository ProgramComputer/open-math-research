import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

/-- Retain a fixed positive fraction of the principal square in a companion product. -/
theorem companion_kept_square {x y c T V : ℝ} (hx : |x-c| ≤ T) (hy : |y-c| ≤ V) :
    6/5*c^2 - 5/4*(T^2+V^2+2/5*T*V) ≤ 2*x*y := by
  let a := x-c
  let b := y-c
  have h₁ : a^2 ≤ T^2 := by simpa only [sq_abs,a] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ : b^2 ≤ V^2 := by simpa only [sq_abs,b] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h₃ : a*b ≤ T*V := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))
  dsimp only [a,b] at h₁ h₂ h₃
  nlinarith only [h₁,h₂,h₃,sq_nonneg (4*c+5*(x-c)+5*(y-c))]

/-- Nonnegative decreasing weights allow a single endpoint charge for an entire cosine sum. -/
theorem weighted_cosine_floor (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (dec : ∀ j, w (j+1) ≤ w j) (k N : ℕ) {θ : ℝ} (hS : 0 < sin θ) :
    (∑ i ∈ range N, w (k+i)) - w k/sin θ ≤
      ∑ i ∈ range N, 2*w (k+i)*cos (((k+i:ℕ):ℝ)*θ)^2 := by
  let g (j : ℕ) := (1+sin (2*((j:ℝ)*θ)-θ))/(2*sin θ)
  have hg (j : ℕ) : 0 ≤ g j := div_nonneg (by linarith only [neg_one_le_sin (2*((j:ℝ)*θ)-θ)]) (by positivity)
  have cap : g k ≤ 1/sin θ := by
    dsimp only [g]
    apply (div_le_div_iff₀ (by positivity) hS).mpr
    nlinarith only [mul_nonneg hS.le (sub_nonneg.mpr (sin_le_one (2*((k:ℝ)*θ)-θ)))]
  have phase (j : ℕ) : g (j+1)-g j = 2*cos ((j:ℝ)*θ)^2-1 := by
    dsimp only [g]
    rw [show 2*(((j+1:ℕ):ℝ)*θ)-θ = 2*((j:ℝ)*θ)+θ by push_cast; ring,
      sin_add,sin_sub,cos_two_mul]
    field_simp
    nlinarith only [sin_sq_add_cos_sq ((j:ℝ)*θ),
      congrArg (fun z : ℝ => z*sin θ) (sin_sq_add_cos_sq ((j:ℝ)*θ))]
  have tel (M : ℕ) : w (k+M)*g (k+M)-w k*g k ≤
      ∑ i ∈ range M, w (k+i)*(2*cos (((k+i:ℕ):ℝ)*θ)^2-1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ,←phase]
      have step := mul_le_mul_of_nonneg_right (dec (k+M)) (hg (k+M+1))
      change w (k+M+1)*g (k+M+1)-w k*g k ≤ _
      linarith only [ih,step]
  have he : (∑ i ∈ range N, w (k+i)*(2*cos (((k+i:ℕ):ℝ)*θ)^2-1)) =
      (∑ i ∈ range N, 2*w (k+i)*cos (((k+i:ℕ):ℝ)*θ)^2) - ∑ i ∈ range N, w (k+i) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring
  have wcap := mul_le_mul_of_nonneg_left cap (hw k)
  rw [show w k*(1/sin θ) = w k/sin θ by ring] at wcap
  have total := tel N
  rw [he] at total
  linarith only [total,wcap,mul_nonneg (hw (k+N)) (hg (k+N))]

#print axioms companion_kept_square
#print axioms weighted_cosine_floor
end OpenMathResearch.LongCycleExcedances

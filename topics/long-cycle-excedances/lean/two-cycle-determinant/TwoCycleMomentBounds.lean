import TwoCycleHalfBounds
import TwoCycleRowProjection

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset LongCycleBounds.Band

private theorem scalar_principal (θ α : ℝ) (hS : sin θ ≠ 0) (m : ℕ) :
    sin (α+θ)/sin θ*cos ((m:ℝ)*θ) -
      sin α/sin θ*cos (((m+1:ℕ):ℝ)*θ) = cos (α-(m:ℝ)*θ) := by
  rw [Nat.cast_succ,add_mul,one_mul,sin_add,cos_add,cos_sub]
  field_simp
  ring

/-- Both the plain and projected physical cycle errors use the fixed
real-coordinate moment at the same original height and radius. -/
theorem two_cycle_moment_bounds {n m d : ℕ} (hd : 3 ≤ d) (hm : 2*d ≤ m)
    (hdeg : d*n ≤ 96*m) {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ)
    (hangle : 6/5 ≤ (n:ℝ)*sin θ^2) (α : ℝ) :
    let r := π/sin θ
    let M := scaledMoment r (-exp (-(r*cos θ)))
    |M m - cos ((m:ℝ)*θ)| ≤ (twoCycleBudget d false:ℝ) ∧
      |twoCycleContrast (sin (α+θ)/sin θ) (sin α/sin θ) M m - cos (α-(m:ℝ)*θ)| ≤
        (twoCycleBudget d true:ℝ) := by
  let r := π/sin θ
  let M := scaledMoment r (-exp (-(r*cos θ)))
  let f (i : ℕ) := twoCyclePole θ (2*(i:ℝ)+1)
  let A (j : ℕ) := ∑' i, f i^j
  let u := sin (α+θ)/sin θ
  let v := sin α/sin θ
  let g (i : ℕ) := (u:ℂ)*f i^m-(v:ℂ)*f i^(m+1)
  have hdeg₁ : d*n ≤ 96*(m+1) := by omega
  have h₀ := two_cycle_plain_bounds hd hm hdeg hS hangle
  have h₁ := two_cycle_plain_bounds hd (by omega : 2*d ≤ m+1) hdeg₁ hS hangle
  have e₀ : M m = (A m).re := two_cycle_moment_eq hS hC (by omega) h₀.1
  have e₁ : M (m+1) = (A (m+1)).re := two_cycle_moment_eq hS hC (by omega) h₁.1
  change |M m - _| ≤ _ ∧ |twoCycleContrast u v M m - _| ≤ _
  refine ⟨by rw [e₀]; exact h₀.2,?_⟩
  have ht (N : ℕ) : (∑ i ∈ range N, ‖g (i+1)‖) ≤ (twoCycleBudget d true:ℝ) := by
    apply le_trans _ (two_cycle_physical_prefix hd (by omega : 2*d ≤ m+1) hdeg₁ hS hangle true N)
    apply sum_le_sum
    intro i _
    let p := 3+2*(i:ℝ)
    let w : ℂ := (cos θ:ℂ)+Complex.I*(p:ℂ)*(sin θ:ℂ)
    have hp₀ : 0 < p := by dsimp only [p]; positivity
    have hp : 1 ≤ |p| := by rw [abs_of_pos hp₀]; dsimp only [p]; linarith [Nat.cast_nonneg (α:=ℝ) i]
    have hw : w ≠ 0 := by
      intro hz
      have hi := congrArg Complex.im hz
      have him : w.im = p*sin θ := by
        simp only [w,Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,
          add_zero,zero_add,sub_zero]
      rw [him,Complex.zero_im] at hi
      exact (mul_ne_zero hp₀.ne' hS.ne') hi
    have h := two_cycle_project_norm hS.ne' hp (rfl : w = _) hw m (α:=α)
    have hf : f (i+1) = w⁻¹ := by
      unfold f twoCyclePole w p
      rw [show 2*((i+1:ℕ):ℝ)+1 = 3+2*(i:ℝ) by push_cast; ring]
    dsimp only [g]
    rw [hf]
    have hlin : (u:ℂ)*w⁻¹^m-(v:ℂ)*w⁻¹^(m+1) =
        ((sin (α+θ):ℂ)*w⁻¹^m-(sin α:ℂ)*w⁻¹^(m+1))/(sin θ:ℂ) := by
      dsimp only [u,v]
      rw [Complex.ofReal_div,Complex.ofReal_div]
      ring
    rw [hlin]
    change _ ≤ p*‖w⁻¹‖^(m+1)
    rwa [abs_of_pos hp₀,mul_comm (‖w⁻¹‖^(m+1)) p] at h
  have H := (two_cycle_first_mode ht).2
  have sumG : HasSum g ((u:ℂ)*A m-(v:ℂ)*A (m+1)) :=
    (h₀.1.hasSum.mul_left (u:ℂ)).sub (h₁.1.hasSum.mul_left (v:ℂ))
  have hreal : (∑' i, g i).re = twoCycleContrast u v M m := by
    rw [sumG.tsum_eq,twoCycleContrast,e₀,e₁]
    simp [Complex.mul_re]
  have head (j : ℕ) : (f 0^j).re = cos ((j:ℝ)*θ) := by
    simpa only [f,twoCyclePole,Nat.cast_zero,mul_zero,zero_add,Complex.ofReal_one,mul_one] using
      two_cycle_principal_power θ j
  have hg₀ : (g 0).re = cos (α-(m:ℝ)*θ) := by
    dsimp only [g]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,head]
    exact scalar_principal θ α hS.ne' m
  rwa [hreal,hg₀] at H

#print axioms two_cycle_moment_bounds
end OpenMathResearch.LongCycleExcedances

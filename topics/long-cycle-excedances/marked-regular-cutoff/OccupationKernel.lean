import PrimitivePoleKernel
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real
open private primitive_pole_radius from PrimitivePoleKernel

/-- A single kernel for both the retained occupied factors and the distinguished
pole. The exponent can decrease at small cutoffs. -/
def occupationKernel (e : ℕ) (u x g p : ℝ) : ℝ :=
  ((1+(p^2-1)*u*g/(2*(e:ℝ)*x))^e)⁻¹

theorem occupation_kernel_of_load {e m : ℕ} (he : 0 < e) (hm : 2*e ≤ m)
    {u x g θ : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hg : 0 ≤ g) (hS : 0 < sin θ)
    (hload : u*g ≤ (m:ℝ)*sin θ^2*x) (q : ℤ) :
    ‖primitiveAngularPole q θ‖^m ≤ occupationKernel e u x g (primitiveOddNumber q) := by
  let v := primitiveOddNumber q^2-1
  have hv : 0 ≤ v := sub_nonneg.mpr (by
    simpa only [one_pow,sq_abs] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (primitive_odd_abs_ge_one q) 2)
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hm' : 2*(e:ℝ) ≤ m := by exact_mod_cast hm
  have hc : 0 ≤ v*u*g/(2*(e:ℝ)*x) := by positivity
  have hcv : v*u*g/(2*(e:ℝ)*x) ≤ ((m:ℝ)/(2*(e:ℝ)))*(v*sin θ^2) := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      v*u*g = v*(u*g) := by ring
      _ ≤ v*((m:ℝ)*sin θ^2*x) := mul_le_mul_of_nonneg_left hload hv
      _ = _ := by field_simp <;> ring
  obtain ⟨hp,hs⟩ := primitive_pole_radius q hS
  have h := primitive_pow_bernoulli hp (mul_nonneg hv (sq_nonneg _)) hs he hm' hc hcv
  rwa [Real.rpow_natCast] at h

/-- Convert the slab and residual degree bounds to the load required above. -/
theorem occupation_kernel_of_ratio {n k e m : ℕ} (he : 0 < e) (hm : 2*e ≤ m)
    {u x g θ : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hg : 0 ≤ g) (hS : 0 < sin θ)
    (hUs : u ≤ (n:ℝ)*sin θ^2) (hnx : (n:ℝ) ≤ x*(k:ℝ)) (hgm : g*(k:ℝ) ≤ m)
    (q : ℤ) :
    ‖primitiveAngularPole q θ‖^m ≤ occupationKernel e u x g (primitiveOddNumber q) := by
  apply occupation_kernel_of_load he hm hx hu hg hS _ q
  calc
    u*g ≤ ((n:ℝ)*sin θ^2)*g := mul_le_mul_of_nonneg_right hUs hg
    _ ≤ ((x*k)*sin θ^2)*g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnx (sq_nonneg _)) hg
    _ = (g*k)*(sin θ^2*x) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hgm (mul_nonneg (sq_nonneg _) hx.le)

#print axioms occupation_kernel_of_load
#print axioms occupation_kernel_of_ratio
end OpenMathResearch.LongCycleExcedances

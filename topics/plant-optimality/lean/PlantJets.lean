import PlantBase

/-! The two plant maps and their first derivatives agree with the model
at the sampled inputs. The fourth power in `flat` also hides the curvature. -/
namespace Economic
noncomputable section

theorem peak_smooth (a : ℝ) : ContDiff ℝ ⊤ (peak a) := by
  unfold peak z
  fun_prop

theorem flat_smooth (a : ℝ) : ContDiff ℝ ⊤ (flat a) := by
  unfold flat z
  fun_prop

private theorem dz (x : ℝ) : HasDerivAt z (2*x-1) x := by
  have h := hasDerivAt_id' x
  convert h.mul (h.sub_const 1) using 1
  · rfl
  · ring

theorem peak_deriv (a : ℝ) :
    deriv (peak a) = fun x => 1 + z x * ((2*x-1) * (a*(3*z x-6)-1/3)) := by
  funext x
  have h := (((dz x).sub_const 3).const_mul a).sub_const (1/6)
  convert ((hasDerivAt_id' x).add (((dz x).pow 2).mul h)).deriv using 1
  · rfl
  · norm_num [Pi.pow_apply]
    ring

theorem flat_deriv (a : ℝ) :
    deriv (flat a) = fun x => 1 + z x ^ 3 * ((2*x-1) * (a*(10*z x-20)-1/12)) := by
  funext x
  have h := ((((dz x).const_mul 2).sub_const 5).const_mul a).sub_const (1/48)
  convert ((hasDerivAt_id' x).add (((dz x).pow 4).mul h)).deriv using 1
  · rfl
  · norm_num [Pi.pow_apply]
    ring

theorem peak_jet (a x : ℝ) (hx : x = 0 ∨ x = 1) :
    peak a x = x ∧ deriv (peak a) x = 1 := by
  rw [peak_deriv]
  rcases hx with rfl | rfl <;> simp [peak, z]

theorem flat_jet (a x : ℝ) (hx : x = 0 ∨ x = 1) :
    flat a x = x ∧ deriv (flat a) x = 1 ∧ deriv (deriv (flat a)) x = 0 := by
  rw [flat_deriv]
  have hz : z x = 0 := by rcases hx with rfl | rfl <;> simp [z]
  refine ⟨by simp [flat, hz], by simp [hz], ?_⟩
  have h : DifferentiableAt ℝ (fun t => (2*t-1) * (a*(10*z t-20)-1/12)) x := by
    unfold z
    fun_prop
  convert ((((dz x).pow 3).mul h.hasDerivAt).const_add 1).deriv using 1
  norm_num [hz]

theorem peak_curvature (a : ℝ) : deriv (deriv (peak a)) 1 = -6*a-1/3 := by
  rw [peak_deriv]
  have h : DifferentiableAt ℝ (fun t => (2*t-1) * (a*(3*z t-6)-1/3)) 1 := by
    unfold z
    fun_prop
  convert (((dz 1).mul h.hasDerivAt).const_add 1).deriv using 1
  norm_num [z]
  ring

end
end Economic

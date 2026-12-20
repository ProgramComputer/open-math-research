import PowerBase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Endpoint derivatives of the logarithm of a power secant. -/

noncomputable section
namespace PowerOrder

private lemma increasing_from {f : ℝ → ℝ} {x z : ℝ} (hxz : x ≤ z)
    (hd : ∀ t : ℝ, x ≤ t → ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    f x ≤ f z := by
  have hf : DifferentiableOn ℝ f (Set.Ici x) := by
    intro t ht
    obtain ⟨_, hd', _⟩ := hd t ht
    exact hd'.differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici x) hf.continuousOn
    (hf.mono interior_subset) _ (Set.mem_Ici.mpr (le_refl x)) (Set.mem_Ici.mpr hxz) hxz
  intro t ht
  obtain ⟨_, hd', h⟩ := hd t (interior_subset ht)
  exact hd'.deriv.symm ▸ h

/-- The tangent inequality for a concave power at a positive argument. -/
private lemma tangent {p x t : ℝ} (hp : 0 < p) (hp1 : p < 1) (hx : 0 < x) (ht : 0 < t) :
    x ^ p ≤ t ^ (p - 1) * ((1 - p) * t + p * x) := by
  have h := rpow_one_add_le_one_add_mul_self
    (s := x/t - 1) (by linarith [div_pos hx ht]) hp.le hp1.le
  rw [add_sub_cancel, Real.div_rpow hx.le ht.le] at h
  rw [Real.rpow_sub_one ht.ne']
  have htp := Real.rpow_pos_of_pos ht p
  field_simp at h ⊢
  linarith only [h]

/-- The tangent inequality for the derivative of a concave power.
Bernoulli is applied with exponent 2-p, which is greater than one. -/
private lemma tangent_derivative {p x t : ℝ} (hp1 : p < 1) (hx : 0 < x) (ht : 0 < t) :
    t ^ (p - 1) + (1 - p) * (t - x) * t ^ (p - 1 - 1) ≤ x ^ (p - 1) := by
  have h := one_add_mul_self_le_rpow_one_add
    (s := t/x - 1) (by linarith [div_pos ht hx]) (p := 2-p) (by linarith)
  rw [add_sub_cancel, Real.div_rpow ht.le hx.le, Real.rpow_sub ht, Real.rpow_sub hx,
    Real.rpow_two, Real.rpow_two] at h
  rw [Real.rpow_sub_one ht.ne' (p-1), Real.rpow_sub_one ht.ne', Real.rpow_sub_one hx.ne']
  have htp := Real.rpow_pos_of_pos ht p
  have hxp := Real.rpow_pos_of_pos hx p
  field_simp at h ⊢
  linarith only [h]

/-- The two derivative bounds that involve the right endpoint share one inequality. -/
private lemma power_comparison {p x z : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hx : 0 < x) (hxz : x < z) :
    x ^ p * ((1+p)*z + (1-p)*x) ≤ z ^ p * ((1-p)*z + (1+p)*x) := by
  let f (t : ℝ) := t ^ p * ((1-p)*t + (1+p)*x) - x ^ p * ((1+p)*t + (1-p)*x)
  have h : f x ≤ f z := by
    apply increasing_from hxz.le
    intro t hxt
    have ht := hx.trans_le hxt
    have hd := Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
    have D := hasDerivAt_id' t
    refine ⟨_, (hd.mul ((D.const_mul (1-p)).add_const ((1+p)*x))).sub
      (((D.const_mul (1+p)).add_const ((1-p)*x)).const_mul (x ^ p)), ?_⟩
    have H := mul_nonneg (show 0 ≤ 1+p by linarith)
      (sub_nonneg.mpr (tangent hp hp1 hx ht))
    have E : t ^ (p - 1) * t = t ^ p := by
      rw [Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']
    linarith only [H, E, congrArg (fun u : ℝ => p * u) E]
  unfold f at h
  linarith only [h]

/-- Trapezoid bound for the derivative, proved by varying the right endpoint. -/
private lemma trapezoid {p x z : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hx : 0 < x) (hxz : x < z) :
    2 * (z ^ p - x ^ p) ≤ p * (z - x) * (x ^ (p-1) + z ^ (p-1)) := by
  let f (t : ℝ) := p * (t-x) * (x ^ (p-1) + t ^ (p-1)) - 2 * (t ^ p - x ^ p)
  have h : f x ≤ f z := by
    apply increasing_from hxz.le
    intro t hxt
    have ht := hx.trans_le hxt
    have hd := Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
    have hd' := Real.hasDerivAt_rpow_const (p := p-1) (Or.inl ht.ne')
    refine ⟨_, ((((hasDerivAt_id' t).sub_const x).const_mul p).mul
      (hd'.const_add (x ^ (p-1)))).sub ((hd.sub_const (x ^ p)).const_mul 2), ?_⟩
    linarith only [mul_nonneg hp.le (sub_nonneg.mpr (tangent_derivative hp1 hx ht))]
  unfold f at h
  linarith only [h]

theorem endpoint_bounds {p x z : ℝ} (hp : 0 < p) (hp1 : p < 1) (hx : 0 < x)
    (hxz : x < z) :
    leftD p x z ≤ -(1-p)/(2*z) ∧ rightD p x z ≤ -(1-p)/(2*z) ∧
    -(1-p)/(2*x) + -(1-p)/(2*z) ≤ leftD p x z + rightD p x z := by
  have hz := hx.trans hxz
  have hd := sub_pos.mpr hxz
  have hpow := sub_pos.mpr (Real.rpow_lt_rpow hx.le hxz hp)
  have h := power_comparison hp hp1 hx hxz
  have hr : rightD p x z ≤ -(1-p)/(2*z) := by
    unfold rightD
    rw [Real.rpow_sub_one hz.ne']
    field_simp
    linarith only [h]
  refine ⟨le_trans ?_ hr, hr, ?_⟩
  · unfold leftD rightD
    field_simp
    linarith only [trapezoid hp hp1 hx hxz]
  · unfold leftD rightD
    rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hz.ne']
    rw [show ∀ a b c : ℝ, (a-b) + (c-a) = c-b by intros; ring]
    field_simp
    linarith only [h]

end PowerOrder

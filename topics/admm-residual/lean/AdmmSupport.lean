import AdmmQuestion

/-! Supporting inequalities obtained by testing a block minimizer along a segment. -/

namespace Admm

open scoped InnerProductSpace

variable {X H : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma segment_bound {a b : ℝ} (h : ∀ s : ℝ, 0 < s → s < 1 → a ≤ s * b) :
    a ≤ 0 := by
  by_contra! ha
  have hhalf := h (1/2) (by norm_num) (by norm_num)
  have hb : 0 < 2 * b := by linarith
  have hsmall : a / (2 * b) < 1 := (div_lt_iff₀ hb).2 (by linarith)
  have htest := h _ (div_pos ha hb) hsmall
  linarith only [ha, htest, div_mul_cancel₀ a hb.ne']

private lemma segment_norm (z d : H) (s : ℝ) :
    ‖z + s • d‖ ^ 2 = ‖z‖ ^ 2 + 2 * s * ⟪z, d⟫_ℝ + s ^ 2 * ‖d‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

variable {D : Set X} {f : X → ℝ} {A : X →ₗ[ℝ] H} {c t : ℝ} {x : X} {l h : H}

/-- A minimizer of an augmented block yields a supporting affine function
with the full relative curvature. The residual contains a fixed shift. -/
theorem support (hrel : Relative D f A c) (hx : x ∈ D)
    (hmin : ∀ u ∈ D, f x + ⟪l, A x⟫_ℝ + t/2 * ‖A x + h‖^2 ≤
      f u + ⟪l, A u⟫_ℝ + t/2 * ‖A u + h‖^2) (v : X) (hv : v ∈ D) :
    f x + ⟪-(l + t • (A x + h)), A (v - x)⟫_ℝ + c/2 * ‖A (v - x)‖^2 ≤ f v := by
  rw [inner_neg_left, inner_add_left, real_inner_smul_left, ← sub_nonpos]
  apply segment_bound (b := (c + t)/2 * ‖A (v - x)‖^2)
  intro s hs hs'
  obtain ⟨hin, hf⟩ := hrel x hx v hv s hs hs'
  have hm := hmin _ hin
  have hlin : A ((1 - s) • x + s • v) = A x + s • A (v - x) := by
    rw [map_add, map_smul, map_smul, map_sub, sub_smul, one_smul, smul_sub,
      sub_add_eq_add_sub, add_sub_assoc]
  rw [← neg_sub v x, map_neg, norm_neg] at hf
  rw [hlin, inner_add_right, real_inner_smul_right, add_right_comm (A x) _ h,
    segment_norm] at hm
  apply le_of_mul_le_mul_left _ hs
  linarith only [hf, hm]

/-- At a Lagrangian minimizer the same bound holds without a penalty term. -/
theorem support_zero (hrel : Relative D f A c) (hx : x ∈ D)
    (hmin : ∀ u ∈ D, f x + ⟪l, A x⟫_ℝ ≤ f u + ⟪l, A u⟫_ℝ) (v : X) (hv : v ∈ D) :
    f x + ⟪-l, A (v - x)⟫_ℝ + c/2 * ‖A (v - x)‖^2 ≤ f v := by
  simpa using support (t := 0) (h := 0) (l := l) hrel hx (by simpa using hmin) v hv

end Admm

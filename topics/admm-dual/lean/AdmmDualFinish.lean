import AdmmDualClose
import AdmmScale
import AdmmTail

/-! Shift the final multiplier by n times the residual, then split the initial
energy between the shifted multiplier and the curvature at the last step. -/

open scoped InnerProductSpace
namespace Admm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma split_energy {n C : ℝ} (hn : 0 < n) (hc : 0 < C) (v R z : H) :
    C / (2*n+C) * (‖v‖^2 + ‖z‖^2) ≤
    C / (n+C) * (‖v - n • R‖^2 + ‖z‖^2) + n*C*‖R‖^2 := by
  have hs := sq_nonneg ‖v - (2*n+C) • R‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hs
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have he := mul_nonneg hn.le (add_nonneg hs (sq_nonneg ‖z‖))
  field_simp
  linarith only [he]

private lemma recover {n C L Y : ℝ} (hn : 0 < n) (hc : 0 < C)
    (h : 4*n*L + C / (2*n+C) * Y ≤ Y) :
    (4*n+2*C)*L ≤ Y := by
  have hd : 0 < 2*n+C := by positivity
  have hh := mul_le_mul_of_nonneg_left h hd.le
  rw [mul_add, ← mul_assoc (2*n+C) (C / (2*n+C)), mul_div_cancel₀ _ hd.ne'] at hh
  apply le_of_mul_le_mul_left _ hn
  linarith only [hh]

/-- The shifted square allows us to apply the initial-energy bound while
retaining the terminal objective values in the estimate. -/
theorem dual_finish {n a b M F G : ℝ} (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 0 < b)
    (X Z U u z d E J : H)
    (hm : 2*‖E - n • X - U‖^2 ≤ (n-2)*M)
    (hf : ⟪U,a • U + (X+U) + d⟫_ℝ + ⟪U,z⟫_ℝ ≤ ⟪U,E+J⟫_ℝ)
    (lo : 0 ≤ 2*F-a*‖X‖^2) (lg : 0 ≤ 2*G-b*‖Z‖^2)
    (base : ‖u+n • (X+Z)‖^2 - 2*n*(F+G) + ‖z+U‖^2 + 2*‖X+U‖^2 +
       2*⟪X,E-(X+U)⟫_ℝ + M + (n-1)^2 * ‖d‖^2 - n*‖X‖^2 +
       (a-1)*(1/n*‖E‖^2+‖U‖^2) + b/n*‖J‖^2 ≤
       ‖u+(E+J)‖^2 + ‖z‖^2) :
    (4*n + 2*(a*b/(a+b))) * (⟪u,X+Z⟫_ℝ - (F+G) + ‖d‖^2/2) ≤
      ‖u+(E+J)‖^2 + ‖z‖^2 := by
  let s := b / (a + b)
  let C := a * s
  let h := s / (n - s)
  have hn' : 0 < n := by linarith
  have hs : 0 < s := div_pos hb (by linarith)
  have hC : 0 < C := mul_pos (by linarith : 0 < a) hs
  have hh : 0 ≤ h ∧ h ≤ 1/3 := scale_bounds hn ha hb
  have hc := dual_close d hn ha hh.1 hh.2 hm
  have ht := tail_bound (s := s) (C := C) (h := h) hn ha hb rfl rfl rfl X Z 0 E J U
  simp only [inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at ht
  have hk := scale hn ha hb (u - n • (X+Z)) z U (E+J)
  have hid : u - n • (X+Z) + (E+J) = u+(E+J) - n • (X+Z) := by abel
  dsimp only at hk
  rw [hid] at hk
  have he := split_energy hn' hC (u+(E+J)) (X+Z) z
  have hF := mul_le_mul_of_nonneg_left hf (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hh.1)
  have hL := mul_nonneg hn'.le (add_nonneg lo lg)
  have hsq : ‖u+n • (X+Z)‖^2 = ‖u-n • (X+Z)‖^2 + 4*n*⟪u,X+Z⟫_ℝ := by
    rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right]
    ring
  rw [hsq] at base
  rw [mul_div_assoc a b]
  apply recover hn' hC
  dsimp only [C, h, s] at *
  linarith only [base, hc, ht, hk, he, hF, hL]

end Admm

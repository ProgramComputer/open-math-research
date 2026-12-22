import AdmmClose
import AdmmScale
import AdmmTail

/-! Combining the normalized estimates to obtain the full curvature correction. -/

open scoped InnerProductSpace
namespace Admm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Recover the squared denominator by moving a fraction of the initial energy
back to the right. -/
private lemma recover {n C R Y : ℝ} (hn : 0 < n) (hC : 0 < C)
    (h : n * (n + C) * R + C / (n + C) * Y ≤ Y) :
    (n + C)^2 * R ≤ Y := by
  have hd := add_pos hn hC
  have hh := mul_le_mul_of_nonneg_left h hd.le
  rw [mul_add, ← mul_assoc (n + C) (C / (n + C)), mul_div_cancel₀ _ hd.ne'] at hh
  apply le_of_mul_le_mul_left _ hn
  linarith only [hh]

/-- Combine the bound obtained by summation with the two monotonicity
inequalities and the estimate on accumulated deviations. -/
theorem finish {n a b M : ℝ} (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 0 < b)
    (X Z U u z d E J : H)
    (hm : 2*‖E - n • X - U‖^2 ≤ (n-2)*M)
    (hf : ⟪U,a • U + (X+U) + d⟫_ℝ + ⟪U,z⟫_ℝ ≤ ⟪U,E+J⟫_ℝ)
    (hg : ⟪d,X+Z⟫_ℝ ≤ 0)
    (base : ‖u‖^2 + n^2 * ‖X+Z‖^2 + ‖z+U‖^2 + 2*‖X+U‖^2 +
       2*⟪X,E-(X+U)⟫_ℝ + M + (n-1)^2 * ‖d‖^2 - 2*n*⟪d,X⟫_ℝ +
       (a-1)*(1/n*‖E‖^2+n*‖X‖^2+‖U‖^2) + b/n*‖J‖^2+n*b*‖Z‖^2 ≤
       ‖u+(E+J)‖^2 + ‖z‖^2) :
    (n+a*b/(a+b))^2 * ‖X+Z‖^2 ≤ ‖u+(E+J)‖^2 + ‖z‖^2 := by
  let s := b / (a + b)
  let C := a * s
  let h := s / (n - s)
  have hn' : 0 < n := by linarith
  have hs : 0 < s := div_pos hb (by linarith)
  have hC : 0 < C := mul_pos (by linarith : 0 < a) hs
  have hh : 0 ≤ h ∧ h ≤ 1/3 := scale_bounds hn ha hb
  have hc := close d hn ha hh.1 hh.2 hm
  have ht := tail_bound (s := s) (C := C) (h := h) hn ha hb rfl rfl rfl X Z d E J U
  have hk := scale hn ha hb u z U (E + J)
  have hF := mul_le_mul_of_nonneg_left hf (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hh.1)
  have hG := mul_le_mul_of_nonneg_left hg
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn'.le) hs.le)
  rw [mul_div_assoc a b]
  apply recover hn' hC
  linarith only [base, hc, ht, hk, hF, hG]

end Admm

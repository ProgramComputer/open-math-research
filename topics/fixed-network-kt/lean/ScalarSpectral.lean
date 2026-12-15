import ScalarRadius
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Normed

namespace Gossip
open Filter
open scoped Matrix.Norms.Operator

variable {N : ℕ} [NeZero N]

/-- The averaging matrix is a projection. Double stochasticity makes it
the stationary part of every positive power, even without symmetry. -/
private theorem stationary (W : Mat N) (hw : Stoch W) (q : ℕ) :
    (W - J N) ^ (q + 1) = W ^ (q + 1) - J N := by
  have hR : W * J N = J N := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, ← Finset.sum_mul, hw.row, one_mul]
  have hL : J N * W = J N := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, ← Finset.mul_sum, hw.col, mul_one]
  have hJ : J N * J N = J N := by
    ext i j
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp [Matrix.mul_apply, J, Finset.sum_const, nsmul_eq_mul, hn]
  have hR' (n : ℕ) : W ^ n * J N = J N := by
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih => rw [pow_succ, mul_assoc, hR, ih]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ih, sub_mul, mul_sub, mul_sub, hR', hL, hJ, sub_self, sub_zero, ← pow_succ]

/-- A finite, time-independent budget follows from the spectral gap. -/
theorem budget (W : Mat N) (hw : Stoch W) (hs : Stable W) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ i j, |(W^q) i j - (N:ℝ)⁻¹| ≤ (1/1024 : ℝ) / N := by
  let A := (W - J N).map Complex.ofReal
  have hA : spectralRadius ℂ A < 1 := hs
  have hr : gelfandRadius A < 1 := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_one] at hA
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hA
  obtain ⟨r, har, hr1⟩ := exists_between hr
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A har
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      ((gelfandRadius_nonneg A).trans har.le) hr1).const_mul C
  rw [mul_zero] at ht
  have he : 0 < (1/1024 : ℝ) / N :=
    div_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos N))
  obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually_le_const he)
  refine ⟨k+1, Nat.succ_pos _, ?_⟩
  intro i j
  have h := (Matrix.norm_apply_le_linfty_opNorm (A ^ (k+1)) i j).trans
    ((hC (k+1)).trans (hk _ (Nat.le_succ k)))
  change ‖(((W - J N).map Complex.ofRealHom) ^ (k+1)) i j‖ ≤ _ at h
  rw [← Matrix.map_pow, stationary W hw k, Matrix.map_apply] at h
  change ‖Complex.ofReal ((W ^ (k+1)) i j - (N:ℝ)⁻¹)‖ ≤ _ at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

end Gossip

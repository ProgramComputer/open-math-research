import LDots

/-! Uniform choice of the curvature parameter for the two-square certificate. -/

namespace Composition

lemma parameters {t : ℝ} (ht : 0 < t) (ht' : t ≤ 25/18) :
    ∃ κ A D : ℝ, 0 ≤ κ ∧ κ ≤ 11/27 ∧ A = 1-κ*t ∧ D = A^2 + t*(1+A) ∧
      0 ≤ A ∧ 0 < D ∧ 0 ≤ 1+2*A-t*(1+A) ∧ 128*t*A^2 ≤ 27*D := by
  let a := 1 - 11/27*t
  have ha : 0 < a := by unfold a; linarith
  by_cases h : 0 ≤ 1+2*a-t*(1+a)
  · refine ⟨11/27, a, a^2+t*(1+a), by norm_num, le_rfl, rfl, rfl, ha.le, ?_, h, ?_⟩
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ht (by linarith))
    · have e : 729*(27*(a^2+t*(1+a))-128*t*a^2) = (27-8*t)*(44*t-27)^2 := by
        unfold a
        ring
      linarith only [e, mul_nonneg (show 0 ≤ 27-8*t by linarith) (sq_nonneg (44*t-27))]
  · have h2 : 0 < 2-t := by linarith
    have h1 : 0 < t-1 := by linarith [mul_pos h2 ha]
    let A := (t-1)/(2-t)
    have hA : 0 < A := div_pos h1 h2
    have he : A*(2-t) = t-1 := div_mul_cancel₀ _ h2.ne'
    have hAa : a ≤ A := (le_div_iff₀ h2).mpr (by linarith)
    have hA1 : A ≤ 1 := (div_le_iff₀ h2).mpr (by linarith)
    refine ⟨(1-A)/t, A, (1+A)^2, div_nonneg (by linarith) ht.le, ?_, ?_, ?_, hA.le,
      pow_pos (by linarith) 2, by linarith, ?_⟩
    · exact (div_le_iff₀ ht).mpr (by unfold a at hAa; linarith)
    · rw [div_mul_cancel₀ _ ht.ne']
      ring
    · linarith
    · have he' : (t-1)*(1+A) = A := by linarith
      have hb : (t-1)^2 ≤ ((25/18:ℝ)-1)^2 :=
        pow_le_pow_left₀ h1.le (by linarith) 2
      have hp : 128*t*(t-1)^2 ≤ 27 := by
        linarith only [mul_le_mul ht' hb (sq_nonneg _) (by norm_num)]
      calc
        128*t*A^2 = 128*t*(t-1)^2*(1+A)^2 := by
          rw [mul_assoc (128*t) ((t-1)^2), ← mul_pow, he']
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (sq_nonneg _)

end Composition

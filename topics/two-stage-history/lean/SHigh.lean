import SForms

/-!
# A trial vector for the upper endpoint

Write m = n + 12. Keep the profile j(12-j) only on the last twelve
indices, where j = i - n. Alternating signs turn each consecutive
difference into a sum of two profile values, up to a sign.
-/

noncomputable section
namespace Threshold
open Finset

private def highCoeff (n i : ℕ) : ℝ :=
  (-1 : ℝ)^i * max 0 ((i : ℝ) - n) * ((n : ℝ) + 12 - i)

private def profile (j : ℕ) : ℝ := (j : ℝ) * (12 - j : ℝ)

private lemma high_zero {n i : ℕ} (hi : i ≤ n) : highCoeff n i = 0 := by
  have h : (i : ℝ) - n ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hi)
  simp [highCoeff, max_eq_left h]

private lemma high_tail (n j : ℕ) :
    highCoeff n (n + j) = (-1 : ℝ)^(n + j) * profile j := by
  rw [highCoeff, Nat.cast_add, add_sub_cancel_left, max_eq_right (Nat.cast_nonneg j)]
  unfold profile
  ring

private lemma high_sign (i : ℕ) : ((-1 : ℝ)^i)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma high_diff (n j : ℕ) :
    (highCoeff n (n + j) - highCoeff n (n + j + 1))^2 = (profile j + profile (j + 1))^2 := by
  rw [Nat.add_assoc, high_tail, high_tail, ← Nat.add_assoc, pow_succ (-1 : ℝ) (n + j),
    mul_neg_one, neg_mul, sub_neg_eq_add, ← mul_add, mul_pow, high_sign, one_mul]

private lemma high_size (n : ℕ) :
    sizeForm (n + 12) (highCoeff n) = 8294 * (n : ℝ) + 58058 := by
  rw [sizeForm, sum_range_add]
  have hz : ∑ i ∈ range n, (i + 1 : ℝ) * (highCoeff n i)^2 = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [high_zero (mem_range.mp hi).le]
  rw [hz, zero_add]
  calc
    _ = ∑ j ∈ range 12, ((n : ℝ) + j + 1) * (profile j)^2 := by
      apply sum_congr rfl
      intro j _
      rw [Nat.cast_add, high_tail, mul_pow, high_sign, one_mul]
    _ = _ := by
      norm_num [sum_range_succ, profile]
      ring

private lemma high_step (n : ℕ) :
    stepForm (n + 12) (highCoeff n) =
      32604 * (n : ℝ)^2 + 456456 * (n : ℝ) + 1756040 := by
  rw [stepForm, sum_range_add]
  have hz : ∑ i ∈ range n, (i + 1 : ℝ) * (i + 2 : ℝ) *
      (highCoeff n i - highCoeff n (i + 1))^2 = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    simp [high_zero hi'.le, high_zero (Nat.succ_le_of_lt hi')]
  rw [hz, zero_add]
  calc
    _ = ∑ j ∈ range 12, ((n : ℝ) + j + 1) * ((n : ℝ) + j + 2) *
        (profile j + profile (j + 1))^2 := by
      apply sum_congr rfl
      intro j _
      rw [Nat.cast_add, high_diff]
    _ = _ := by
      norm_num [sum_range_succ, profile]
      ring

/-- The alternating profile gives a quotient strictly above 50m/13. -/
theorem high_trial (m : ℕ) (hm : 256 ≤ m) :
    ∃ c : ℕ → ℝ, c m = 0 ∧ 0 < sizeForm m c ∧ 50 * m * sizeForm m c < 13 * stepForm m c := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 12 := ⟨m - 12, by omega⟩
  refine ⟨highCoeff n, ?_, ?_, ?_⟩
  · norm_num [high_tail, profile]
  · rw [high_size]
    positivity
  · have hn : (244 : ℝ) ≤ n := by exact_mod_cast (show 244 ≤ n by omega)
    have hn' : 0 ≤ (n : ℝ) - 244 := sub_nonneg.mpr hn
    have gap : 0 < 9152 * ((n : ℝ) - 244)^2 + 2520804 * ((n : ℝ) - 244) + 58196424 := by
      positivity
    rw [high_size, high_step, Nat.cast_add]
    norm_num
    linarith only [gap]

end Threshold

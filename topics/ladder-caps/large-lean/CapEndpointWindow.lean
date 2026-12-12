import CapEndpointGraph
import CapRates

noncomputable section

namespace CapRationalEndpoint

/-- Inclusive integer lengths in the large-cap window. -/
def capWindow (s : ℕ) : Finset ℕ := Finset.Icc ((2*s+4)/5) (s/2)

theorem mem_capWindow {s n : ℕ} :
    n ∈ capWindow s ↔ 2*s ≤ 5*n ∧ 2*n ≤ s := by
  simp only [capWindow, Finset.mem_Icc]
  omega

private theorem geometric_window {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (a b : ℕ) :
    ∑ n ∈ Finset.Icc a b, q^n ≤ q^a / (1-q) := by
  have heq : Finset.Icc a b = Finset.Ico a (b+1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [heq, Finset.sum_Ico_eq_sum_range]
  simp only [pow_add, ← Finset.mul_sum]
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hq _)

private theorem real_rate (s n : ℕ) (h : 2*s ≤ 5*n) :
    (101/50:ℝ)^s * (37/230:ℝ)^n ≤ (973/1000:ℝ)^s := by
  have hz : (((101/50:ℚ)^s * (37/230:ℚ)^n : ℚ) : ℝ) ≤
      (((973/1000:ℚ)^s : ℚ) : ℝ) :=
    Rat.cast_le.mpr (CapRates.realRootedWindow s n h)
  push_cast at hz
  exact hz

/-- Aggregate bound for rows whose signed correction satisfies the endpoint
estimate. The exact window starts at the ceiling of two fifths of the cap. -/
theorem abs_window_of_rows {s : ℕ} (f : ℕ → ℝ)
    (h : ∀ n ∈ capWindow s, |f n| ≤ (37/10:ℝ)^n/2) :
    (101/50:ℝ)^s * |∑ n ∈ capWindow s, f n / 23^n| ≤
      (597/1000:ℝ)*(973/1000:ℝ)^s := by
  let q : ℝ := 37/230
  let r : ℝ := 101/50
  let a := (2*s+4)/5
  have hq : 0 ≤ q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hden : 0 ≤ 1/(2*(1-q)) := by positivity
  have hpref : 1/(2*(1-q)) ≤ (597/1000:ℝ) := by norm_num [q]
  have hr : 0 ≤ (r:ℝ)^s := by positivity
  calc
    _ ≤ r^s * (∑ n ∈ capWindow s, |f n / 23^n|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr
    _ ≤ r^s * (∑ n ∈ capWindow s, q^n / 2) := by
      apply mul_le_mul_of_nonneg_left _ hr
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_div, abs_of_nonneg (show 0 ≤ (23 : ℝ)^n from pow_nonneg (by norm_num) _)]
      calc
        _ ≤ ((37/10:ℝ)^n/2) / 23^n :=
          div_le_div_of_nonneg_right (h n hn) (by positivity)
        _ = _ := by
          rw [div_div, mul_comm (2:ℝ), ← div_div, ← div_pow]
          norm_num [q]
    _ ≤ r^s * (q^a/(1-q)/2) := by
      apply mul_le_mul_of_nonneg_left _ hr
      have hg := mul_le_mul_of_nonneg_right (geometric_window hq hq1 a (s/2))
        (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      simpa only [div_eq_mul_inv, Finset.sum_mul, capWindow, a] using hg
    _ = (1/(2*(1-q))) * (r^s*q^a) := by
      have hne : 1-q ≠ 0 := (sub_pos.mpr hq1).ne'
      field_simp
    _ ≤ (597/1000:ℝ)*(973/1000:ℝ)^s := by
      have hround : 2*s ≤ 5*a := by dsimp [a]; omega
      exact mul_le_mul hpref (real_rate s a hround)
        (mul_nonneg hr (pow_nonneg hq _)) (by norm_num)

#print axioms abs_window_of_rows

end CapRationalEndpoint

import ExactRates

/-! The normalized price of covering in a band. The denominator also
handles a gauge which vanishes on an interval. -/

noncomputable section

namespace ExactGauge

def ratio (h : ℝ → ℝ) (j : ℕ) (d : ℝ) : ℝ :=
  depth j * d^2 / (depth j * d^2 + h d)

def weight (h : ℝ → ℝ) (j : ℕ) : ℝ :=
  sSup (ratio h j '' Set.Icc (bot j) (top j))

variable {h : ℝ → ℝ}

private theorem range_pos (j : ℕ) : bot j ≤ top j := by
  rw [← top_succ]
  exact top_anti (Nat.le_succ _)

private theorem ratio_bounds (hh : ∀ d, 0 ≤ d → 0 ≤ h d)
    {j : ℕ} {d : ℝ} (hd : bot j ≤ d) :
    0 < ratio h j d ∧ ratio h j d ≤ 1 := by
  have hd' := (bot_pos _).trans_le hd
  have hh' := hh d hd'.le
  have hD := depth_pos j
  unfold ratio
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem ratio_le (hh : ∀ d, 0 ≤ d → 0 ≤ h d)
    {j : ℕ} {d : ℝ} (hd : bot j ≤ d) (hu : d ≤ top j) :
    ratio h j d ≤ weight h j := by
  refine le_csSup ⟨1, ?_⟩ ⟨d, ⟨hd, hu⟩, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact (ratio_bounds hh hr.1).2

theorem weight_pos (hh : ∀ d, 0 ≤ d → 0 ≤ h d) (j : ℕ) : 0 < weight h j :=
  (ratio_bounds hh (le_refl (bot j))).1.trans_le (ratio_le hh le_rfl (range_pos j))

theorem weight_le (hh : ∀ d, 0 ≤ d → 0 ≤ h d) (j : ℕ) : weight h j ≤ 1 := by
  refine csSup_le ⟨_, bot j, ⟨le_rfl, range_pos j⟩, rfl⟩ ?_
  rintro _ ⟨d, hd, rfl⟩
  exact (ratio_bounds hh hd.1).2

theorem expensive (hh : ∀ d, 0 ≤ d → 0 ≤ h d) (j : ℕ) (d : ℝ)
    (hd : bot j ≤ d) (hu : d ≤ top j) (hw : weight h j < 1/2) :
    (depth j:ℝ)*d^2 ≤ 2 * weight h j * h d := by
  have hd' := (bot_pos _).trans_le hd
  have hh' := hh d hd'.le
  have hD := depth_pos j
  have he := ratio_le hh hd hu
  unfold ratio at he
  have ho := (div_le_iff₀ (by positivity)).mp he
  nlinarith only [ho, mul_le_mul_of_nonneg_right hw.le
    (show 0 ≤ (depth j:ℝ)*d^2 by positivity)]

theorem bargain (hh : ∀ d, 0 ≤ d → 0 ≤ h d) (j : ℕ) :
    ∃ d : ℝ, bot j ≤ d ∧ d ≤ top j ∧ weight h j * h d ≤ 2 * depth j * d^2 := by
  have hw := weight_pos hh j
  have hlt : weight h j / 2 < weight h j := half_lt_self hw
  obtain ⟨_, ⟨d, ⟨hd, hu⟩, rfl⟩, he⟩ :=
    exists_lt_of_lt_csSup (s := ratio h j '' Set.Icc (bot j) (top j))
      ⟨_, bot j, ⟨le_rfl, range_pos j⟩, rfl⟩ hlt
  have hd' := (bot_pos _).trans_le hd
  have hh' := hh d hd'.le
  have hD := depth_pos j
  unfold ratio at he
  have ho := (lt_div_iff₀ (by positivity)).mp he
  exact ⟨d, hd, hu, by nlinarith only [ho, show 0 ≤ weight h j * (depth j:ℝ)*d^2 by positivity]⟩

end ExactGauge

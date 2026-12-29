import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic

/-!
# The cubic certificate for quadratic congestion costs

For loads X ≥ Y the overlap term has nonnegative coefficient. At zero overlap
the difficult direction is close to X/Y = 11/4. We use the integer coordinate
w = 4X - 11Y. In the narrow range -10 ≤ w ≤ -1 its residue class determines
which small values of Y need to be excluded.
-/

noncomputable section

namespace Congestion.SlackPoly

set_option maxHeartbeats 800000

/-- Constant term of the cubic in the deviation coordinate. -/
def remainder (y : ℝ) : ℝ :=
  y * (60011 * y ^ 2 - 12086704 * y + 625081520)

/-- Sixty-four times the quadratic slack when the two sets of users are disjoint. -/
def poly (y w : ℝ) : ℝ :=
  2653917 * w ^ 3 + (38550417 * y + 17181840) * w ^ 2 +
    (-1700953 * y ^ 2 + 212893216 * y + 136470864) * w + remainder y

private lemma form (a b c t w : ℝ) (ha : 0 < a) (hd : 0 ≤ 4 * a * c - b ^ 2) :
    0 ≤ a * t ^ 2 + b * t * w + c * w ^ 2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * a by positivity)
  calc
    0 ≤ (2 * a * t + b * w) ^ 2 + (4 * a * c - b ^ 2) * w ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg _))
    _ = _ := by ring1

private lemma univariate (a b c t : ℝ) (ha : 0 < a) (hd : 0 ≤ 4 * a * c - b ^ 2) :
    0 ≤ a * t ^ 2 + b * t + c := by
  simpa only [one_pow, mul_one] using form a b c t 1 ha hd

private lemma remainder_nonneg (y : ℝ) (hy : 0 ≤ y) : 0 ≤ remainder y := by
  unfold remainder
  apply mul_nonneg hy
  rw [sub_eq_add_neg, ← neg_mul]
  exact univariate 60011 (-12086704) 625081520 y (by norm_num) (by norm_num)

private lemma right_low (y w : ℝ) (hy : 0 ≤ y) (hw : 0 ≤ w) (hle : y ≤ 120) :
    0 ≤ poly y w := by
  have hgap : 0 ≤ 120 - y := sub_nonneg.mpr hle
  have hr := remainder_nonneg y hy
  calc
    0 ≤ 2653917 * w ^ 3 + (38550417 * y + 17181840) * w ^ 2 +
        (1700953 * (120 - y) * y + 8778856 * y + 136470864) * w + remainder y := by
      positivity
    _ = poly y w := by unfold poly; ring1

-- Above 120, two positive quadratic forms absorb the negative mixed terms.
private lemma right_high (t w : ℝ) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    0 ≤ poly (120 + t) w := by
  have hr := remainder_nonneg 120 (by norm_num)
  have h₂ := form 9517256 (-195335504) 4643231880 t w (by norm_num) (by norm_num)
  have h₃ := form 60011 (-1700953) 38550417 t w (by norm_num) (by norm_num)
  calc
    0 ≤ remainder 120 + 316747760 * t + 1189933584 * w + 2653917 * w ^ 3 +
        (9517256 * t ^ 2 + -195335504 * t * w + 4643231880 * w ^ 2) +
        t * (60011 * t ^ 2 + -1700953 * t * w + 38550417 * w ^ 2) := by
      positivity
    _ = poly (120 + t) w := by unfold poly remainder; ring1

private lemma right (y w : ℝ) (hy : 0 ≤ y) (hw : 0 ≤ w) : 0 ≤ poly y w := by
  rcases le_total y 120 with h | h
  · exact right_low y w hy hw h
  · rw [show y = 120 + (y - 120) by ring1]
    exact right_high (y - 120) w (sub_nonneg.mpr h) hw

-- For v = -w at least 11, the load inequality gives v ≤ 7y.
private lemma far_left (y v : ℝ) (hy : 0 ≤ y) (hv : 11 ≤ v) (hvy : v ≤ 7 * y) :
    0 ≤ poly y (-v) := by
  have hr := remainder_nonneg y hy
  have h₁ : 0 ≤ 7 * y - v := sub_nonneg.mpr hvy
  have h₂ : 0 ≤ v - 11 := sub_nonneg.mpr hv
  have h₃ : 0 ≤ v := le_trans (by norm_num : (0 : ℝ) ≤ 11) hv
  calc
    0 ≤ remainder y + 1700953 * y ^ 2 * v + 2653917 * (7 * y - v) * v ^ 2 +
        ((19972998 * y + 17181840) * (v - 11) + 6809762 * y + 52529376) * v := by
      positivity
    _ = poly y (-v) := by unfold poly; ring1

-- On the exceptional line w = -1 the two possible signs meet at y = 87.
private lemma exceptional (y : ℝ) (hy : 3 ≤ y) (hgap : y ≤ 83 ∨ 87 ≤ y) :
    0 ≤ poly y (-1) := by
  rcases hgap with h | h
  · have h₁ : 0 ≤ y - 3 := sub_nonneg.mpr hy
    have h₂ : 0 ≤ 83 - y := sub_nonneg.mpr h
    have h₃ : 0 ≤ 87 - y := sub_nonneg.mpr (le_trans h (by norm_num))
    have h₄ : 0 ≤ y := le_trans (by norm_num : (0 : ℝ) ≤ 3) hy
    calc
      0 ≤ (87 - y) * (60011 * (y - 3) * (83 - y) + 3848 * y + 13541096) := by
        positivity
      _ = poly y (-1) := by unfold poly remainder; ring1
  · have h₁ : 0 ≤ y - 87 := sub_nonneg.mpr h
    calc
      0 ≤ (y - 87) * (60011 * (y - 87) ^ 2 + 5277120 * (y - 87) + 6287824) := by
        positivity
      _ = poly y (-1) := by unfold poly remainder; ring1

-- In each other row, b is the least possible positive load in this residue class.
private lemma row (y w b p q r : ℝ) (h : b ≤ y) (hp : 0 ≤ p)
    (hd : 0 ≤ 4 * 60011 * q - r ^ 2)
    (he : poly y w = p + (y - b) * (60011 * (y - b) ^ 2 + r * (y - b) + q)) :
    0 ≤ poly y w := by
  rw [he]
  exact add_nonneg hp (mul_nonneg (sub_nonneg.mpr h)
    (univariate 60011 r q (y - b) (by norm_num) hd))

set_option maxHeartbeats 2400000 in
private lemma window (Y V K : ℕ) (hy : 0 < Y) (hv : 0 < V) (hu : V ≤ 10)
    (hk : Y + V = 4 * K) : 0 ≤ poly Y (-(V : ℝ)) := by
  have h : V = 1 ∨ V = 2 ∨ V = 3 ∨ V = 4 ∨ V = 5 ∨
      V = 6 ∨ V = 7 ∨ V = 8 ∨ V = 9 ∨ V = 10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Nat.cast_one]
    apply exceptional
    · norm_cast
      omega
    · rcases (show Y ≤ 83 ∨ 87 ≤ Y by omega) with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
  · refine row Y (-2) 2 447288704 319477696 (-8324732) ?_ (by norm_num) (by norm_num) ?_
    · norm_cast
      omega
    · unfold poly remainder
      ring1
  · refine row Y (-3) 1 0 319567968 (-6803812) ?_ (by norm_num) (by norm_num) ?_
    · exact Nat.one_le_cast.mpr hy
    · unfold poly remainder
      ring1
  · refine row Y (-4) 4 1039751040 350932720 (-4562760) ?_ (by norm_num) (by norm_num) ?_
    · norm_cast
      omega
    · unfold poly remainder
      ring1
  · refine row Y (-5) 3 957962496 504504528 (-3041840) ?_ (by norm_num) (by norm_num) ?_
    · norm_cast
      omega
    · unfold poly remainder
      ring1
  · refine row Y (-6) 2 690505600 728733424 (-1520920) ?_ (by norm_num) (by norm_num) ?_
    · norm_cast
      omega
    · unfold poly remainder
      ring1
  · refine row Y (-7) 1 0 1023619408 0 ?_ (by norm_num) (by norm_num) ?_
    · exact Nat.one_le_cast.mpr hy
    · unfold poly remainder
      ring1
  · refine row Y (-8) 4 4233890688 1404210368 2241052 ?_ (by norm_num) (by norm_num) ?_
    · norm_cast
      omega
    · unfold poly remainder
      ring1
  · refine row Y (-9) 3 3754281984 1852577888 3761972 ?_ (by norm_num) (by norm_num) ?_
    · norm_cast
      omega
    · unfold poly remainder
      ring1
  · refine row Y (-10) 2 2422111872 2371602496 5282892 ?_ (by norm_num) (by norm_num) ?_
    · norm_cast
      omega
    · unfold poly remainder
      ring1

/-- Nonnegativity in all integer directions lying on or above X = Y. -/
lemma poly_nonneg (X Y : ℕ) (h : Y ≤ X) :
    0 ≤ poly Y (4 * (X : ℝ) - 11 * (Y : ℝ)) := by
  by_cases h₀ : 11 * Y ≤ 4 * X
  · exact right Y _ (Nat.cast_nonneg Y) (sub_nonneg.mpr (by exact_mod_cast h₀))
  · let V := 11 * Y - 4 * X
    have h₁ : 4 * X + V = 11 * Y := by omega
    have h₂ : 4 * (X : ℝ) + (V : ℝ) = 11 * (Y : ℝ) := by exact_mod_cast h₁
    rw [show 4 * (X : ℝ) - 11 * (Y : ℝ) = -(V : ℝ) by rw [← h₂]; ring1]
    by_cases h₃ : 11 ≤ V
    · have h₄ : V ≤ 7 * Y := by omega
      exact far_left Y V (Nat.cast_nonneg Y) (by exact_mod_cast h₃) (by exact_mod_cast h₄)
    · exact window Y V (3 * Y - X) (by omega) (by omega) (by omega) (by omega)

end Congestion.SlackPoly

end

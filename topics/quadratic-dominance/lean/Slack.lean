import SlackDefs
import SlackPoly

/-!
# Resource inequality for the three dominance tests

For each resource, X and Y are its two loads and Z counts common users.
The slack is the comparison cost minus the scaled dominant cost, plus the
weighted sum of the tests at probabilities zero, one and one half.
-/

noncomputable section

namespace Congestion

set_option maxHeartbeats 800000

private def value (X Y Z j : ℕ) : ℝ :=
  27945740 * (Y : ℝ) ^ (j + 1) - 12466934 * (X : ℝ) ^ (j + 1) +
    11393069 * «first» X Y Z j + 16552671 * lastDiff X Y Z j - 1431820 * curve X Y Z j

private lemma constant_nonneg (X Y Z : ℕ) : 0 ≤ value X Y Z 0 := by
  calc
    0 ≤ 15478806 * (X : ℝ) := by positivity
    _ = value X Y Z 0 := by
      norm_num [value, «first», lastDiff, curve]
      ring1

-- The integrality of a load also applies to a nonnegative difference of loads.
private lemma falling_nonneg (X : ℕ) : 0 ≤ (X : ℝ) * ((X : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos X with h | h
  · simp [h]
  · exact mul_nonneg (Nat.cast_nonneg X) (sub_nonneg.mpr (Nat.one_le_cast.mpr h))

private lemma falling_diff (X Y : ℕ) (h : Y ≤ X) :
    0 ≤ ((X : ℝ) - Y) * ((X : ℝ) - Y - 1) := by
  have hp := falling_nonneg (X - Y)
  rw [Nat.cast_sub h] at hp
  exact hp

private def linear (x y z : ℝ) : ℝ :=
  4085737 * x ^ 2 - 5159602 * x * y + 16552671 * y ^ 2 +
    11393069 * x - 16552671 * y + 5159602 * z

private lemma linear_low (x y z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hd : 0 ≤ y - x)
    (hp : 0 ≤ x * (x - 1)) (hq : 0 ≤ (y - x) * (y - x - 1)) :
    0 ≤ linear x y z := by
  calc
    0 ≤ 15478806 * (x * (x - 1)) + 10319204 * x + 27945740 * x * (y - x) +
        16552671 * ((y - x) * (y - x - 1)) + 5159602 * z := by positivity
    _ = linear x y z := by unfold linear; ring1

private lemma linear_high (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ x - y)
    (hp : 0 ≤ y * (y - 1)) : 0 ≤ linear x y z := by
  calc
    0 ≤ 15478806 * (y * (y - 1)) + 10319204 * y + 3011872 * y * (x - y) +
        4085737 * (x - y) ^ 2 + 11393069 * (x - y) + 5159602 * z := by positivity
    _ = linear x y z := by unfold linear; ring1

private lemma linear_nonneg (X Y Z : ℕ) : 0 ≤ value X Y Z 1 := by
  have h : value X Y Z 1 = linear X Y Z := by
    norm_num [value, «first», lastDiff, curve, linear]
    ring1
  rw [h]
  rcases le_total X Y with hxy | hyx
  · exact linear_low X Y Z (Nat.cast_nonneg X) (Nat.cast_nonneg Z)
      (sub_nonneg.mpr (Nat.cast_le.mpr hxy)) (falling_nonneg X) (falling_diff Y X hxy)
  · exact linear_high X Y Z (Nat.cast_nonneg Y) (Nat.cast_nonneg Z)
      (sub_nonneg.mpr (Nat.cast_le.mpr hyx)) (falling_nonneg Y)

private def quadratic (x y z : ℝ) : ℝ :=
  27945740 * y ^ 3 - 12466934 * x ^ 3 +
    11393069 * ((x - z) * (y + 1) ^ 2 - (y - z) * y ^ 2) +
    16552671 * ((x - z) * x ^ 2 - (y - z) * (x + 1) ^ 2) -
    1431820 * ((x - y) * ((x - y) ^ 2 - 3 * ((x - z) + (y - z)) + 2))

-- For x ≤ y, group the terms using the falling products of x and of y - x.
private lemma quadratic_low (x y z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hd : 0 ≤ y - x)
    (hcommon : 0 ≤ x - z) (hp : 0 ≤ x * (x - 1)) (hq : 0 ≤ (y - x) * (y - x - 1)) :
    0 ≤ quadratic x y z := by
  calc
    0 ≤ 5159602 * (x * (x - 1)) * (3 * x + 1) +
        ((y - x) * (y - x - 1)) * (17984491 * (y - x) + 13689031) +
        55891480 * x ^ 2 * (y - x) + 27945740 * x * (y - x) ^ 2 +
        33105342 * x * ((y - x) * (y - x - 1)) +
        z * 5159602 * (2 * x + 1) + 14195218 * (y - x) * (x - z) := by positivity
    _ = quadratic x y z := by unfold quadratic; ring1

-- For x ≥ y, all terms involving the common users are nonnegative.
-- The disjoint case is the cubic certificate on the integer lattice.
private lemma quadratic_high (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ x - y)
    (hp : 0 ≤ SlackPoly.poly y (4 * x - 11 * y)) : 0 ≤ quadratic x y z := by
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 64 by norm_num)
  calc
    0 ≤ SlackPoly.poly y (4 * x - 11 * y) +
        64 * z * (24514422 * (x - y) + 5159602 * (2 * y + 1)) := by positivity
    _ = 64 * quadratic x y z := by
      unfold quadratic SlackPoly.poly SlackPoly.remainder
      ring1

private lemma quadratic_nonneg (X Y Z : ℕ) (hZ : Z ≤ min X Y) : 0 ≤ value X Y Z 2 := by
  have h : value X Y Z 2 = quadratic X Y Z := by rfl
  rw [h]
  rcases le_total X Y with hxy | hyx
  · have hx : Z ≤ X := hZ.trans (min_le_left X Y)
    exact quadratic_low X Y Z (Nat.cast_nonneg X) (Nat.cast_nonneg Z)
      (sub_nonneg.mpr (Nat.cast_le.mpr hxy)) (sub_nonneg.mpr (Nat.cast_le.mpr hx))
      (falling_nonneg X) (falling_diff Y X hxy)
  · exact quadratic_high X Y Z (Nat.cast_nonneg Y) (Nat.cast_nonneg Z)
      (sub_nonneg.mpr (Nat.cast_le.mpr hyx)) (SlackPoly.poly_nonneg X Y hyx)

/-- Resource inequality for every admissible load triple and each of the
constant, affine and quadratic monomials. All differences are in the reals. -/
lemma slack (X Y Z : ℕ) (hx : Z ≤ X) (hy : Z ≤ Y) (j : ℕ) (hj : j ≤ 2) :
    0 ≤ (27945740 : ℝ) * (Y : ℝ) ^ (j + 1) - 12466934 * (X : ℝ) ^ (j + 1) +
      11393069 * «first» X Y Z j + 16552671 * lastDiff X Y Z j - 1431820 * curve X Y Z j := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact constant_nonneg X Y Z
  · exact linear_nonneg X Y Z
  · exact quadratic_nonneg X Y Z (le_min hx hy)

end Congestion

end

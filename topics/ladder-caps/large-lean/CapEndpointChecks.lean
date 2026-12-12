import CapScalarMajorant
import Mathlib.Tactic.NormNum

noncomputable section

namespace CapRationalEndpoint

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000

def C_two : ℝ := 798173/2500000
def C_half : ℝ := 17771/100000
def C_three : ℝ := 711031/2000000
def C_third : ℝ := 173291/1250000
def C_four : ℝ := 237007/625000
def C_quarter : ℝ := 11373/100000
def L_two : ℝ := 10420652581/1000000000
def L_half : ℝ := 66531503511/10000000000
def L_three : ℝ := 63249109281/5000000000
def L_third : ℝ := 61673321491/10000000000
def L_four : ℝ := 147681060461/10000000000
def L_quarter : ℝ := 5914252721/1000000000

open CapScalarChecks (middleExponent lastExponent rightExponent)

opaque boundaryCoefficientExponent : {n : ℕ // n = 65} := ⟨65, rfl⟩
opaque boundaryExponent : {n : ℕ // n = 61600} := ⟨61600, rfl⟩
opaque growthExponent : {n : ℕ // n = 61620} := ⟨61620, rfl⟩
opaque closingExponent : {n : ℕ // n = 2140} := ⟨2140, rfl⟩

def up (x y : ℝ) : ℝ := (x*y)^rightExponent.val
def down (x y z w : ℝ) : ℝ := (x*y)^middleExponent.val * (z*w)^lastExponent.val

def boundary : ℝ := up C_three C_third / ((4 : ℝ)^boundaryExponent.val * down C_two C_half C_four C_quarter)
def growth : ℝ := ((69/50 : ℝ)^20 * 8^growthExponent.val * up L_three L_third) / ((37/10 : ℝ)^20 * down L_two L_half L_four L_quarter)

theorem boundary_lt : boundary < 2^boundaryCoefficientExponent.val := by
  have checked :
      ((711031/2000000 : ℚ) * (173291/1250000))^rightExponent.val /
        (4^boundaryExponent.val *
          (((798173/2500000 : ℚ) * (17771/100000))^middleExponent.val *
            ((237007/625000 : ℚ) * (11373/100000))^lastExponent.val)) < 2^boundaryCoefficientExponent.val := by
    rw [rightExponent.property, boundaryExponent.property, middleExponent.property, lastExponent.property,
      boundaryCoefficientExponent.property]
    decide +kernel
  unfold boundary up down C_three C_third C_two C_half C_four C_quarter
  have castChecked := Rat.cast_lt (K := ℝ).mpr checked
  push_cast at castChecked
  exact castChecked

theorem growth_lt : growth < (979/1000 : ℝ)^20 := by
  have checked :
      ((69/50 : ℚ)^20 * 8^growthExponent.val *
        ((63249109281/5000000000 : ℚ) * (61673321491/10000000000))^rightExponent.val) /
        ((37/10 : ℚ)^20 *
          (((10420652581/1000000000 : ℚ) * (66531503511/10000000000))^middleExponent.val *
            ((147681060461/10000000000 : ℚ) * (5914252721/1000000000))^lastExponent.val)) <
      (979/1000 : ℚ)^20 := by
    rw [rightExponent.property, growthExponent.property, middleExponent.property, lastExponent.property]
    decide +kernel
  unfold growth up down L_three L_third L_two L_half L_four L_quarter
  have castChecked := Rat.cast_lt (K := ℝ).mpr checked
  push_cast at castChecked
  exact castChecked

theorem closing_lt : (2 : ℝ)^boundaryCoefficientExponent.val * (979/1000 : ℝ)^closingExponent.val < 1 := by
  have checked : (2 : ℚ)^boundaryCoefficientExponent.val * (979/1000 : ℚ)^closingExponent.val < 1 := by
    rw [closingExponent.property, boundaryCoefficientExponent.property]
    decide +kernel
  have castChecked := Rat.cast_lt (K := ℝ).mpr checked
  push_cast at castChecked
  exact castChecked

end CapRationalEndpoint

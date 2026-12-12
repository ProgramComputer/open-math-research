import CapScalarMajorant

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

def up (x y : ℝ) : ℝ := (x*y)^56538
def down (x y z w : ℝ) : ℝ := (x*y)^69016 * (z*w)^18322

def boundary : ℝ := up C_three C_third / ((4 : ℝ)^61600 * down C_two C_half C_four C_quarter)
def growth : ℝ := ((69/50 : ℝ)^20 * 8^61620 * up L_three L_third) / ((37/10 : ℝ)^20 * down L_two L_half L_four L_quarter)

private private opaque boundaryExponent : {n : ℕ // n = 61600} := ⟨61600, rfl⟩
private opaque firstDownExponent : {n : ℕ // n = 69016} := ⟨69016, rfl⟩
private opaque secondDownExponent : {n : ℕ // n = 18322} := ⟨18322, rfl⟩

private theorem groupedPow_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i j k : ℕ) :
    0 < a^i * (b^j * c^k) :=
  mul_pos (pow_pos ha i) (mul_pos (pow_pos hb j) (pow_pos hc k))

theorem boundary_lt_nat : (711031^56538 * 173291^56538 * 2500000^69016 * 100000^87338 * 625000^18322 : ℕ) < 4^61600 * 798173^69016 * 17771^69016 * 237007^18322 * 11373^18322 * 2^65 * 2000000^56538 * 1250000^56538 := by decide

theorem boundary_lt : boundary < 2^65 := by
  unfold boundary up down C_three C_third C_two C_half C_four C_quarter
  have hden :=
    groupedPow_pos (show (0:ℝ) < 4 by norm_num)
      (show (0:ℝ) < 798173/2500000 * (17771/100000) by norm_num)
      (show (0:ℝ) < 237007/625000 * (11373/100000) by norm_num)
      boundaryExponent.val firstDownExponent.val secondDownExponent.val
  rw [← boundaryExponent.property, ← firstDownExponent.property, ← secondDownExponent.property]
  apply (div_lt_iff₀ hden).mpr
  rw [boundaryExponent.property, firstDownExponent.property, secondDownExponent.property]
  simp only [mul_pow, div_pow]
  field_simp
  have hc : (711031^56538 * 173291^56538 * 2500000^69016 * 100000^87338 * 625000^18322 : ℝ) < 4^61600 * 798173^69016 * 17771^69016 * 237007^18322 * 11373^18322 * 2^65 * 2000000^56538 * 1250000^56538 := by
    exact_mod_cast boundary_lt_nat
  simpa only [mul_assoc, mul_comm, mul_left_comm, one_mul, mul_one, one_pow] using hc

private theorem growth_lt_nat : (69^20 * 8^61620 * 63249109281^56538 * 61673321491^56538 * 10000000000^30800 * 10^20 * 1000000000^87338 * 1000^20 : ℕ) < 5000000000^56538 * 979^20 * 50^20 * 37^20 * 10420652581^69016 * 66531503511^69016 * 147681060461^18322 * 5914252721^18322 := by decide

theorem growth_lt : growth < (979/1000 : ℝ)^20 := by
  unfold growth up down L_three L_third L_two L_half L_four L_quarter
  have hden :=
    groupedPow_pos (show (0:ℝ) < 37/10 by norm_num)
      (show (0:ℝ) < 10420652581/1000000000 * (66531503511/10000000000) by norm_num)
      (show (0:ℝ) < 147681060461/10000000000 * (5914252721/1000000000) by norm_num)
      20 firstDownExponent.val secondDownExponent.val
  rw [← firstDownExponent.property, ← secondDownExponent.property]
  apply (div_lt_iff₀ hden).mpr
  rw [firstDownExponent.property, secondDownExponent.property]
  simp only [mul_pow, div_pow]
  field_simp
  have hc : (69^20 * 8^61620 * 63249109281^56538 * 61673321491^56538 * 10000000000^30800 * 10^20 * 1000000000^87338 * 1000^20 : ℝ) < 5000000000^56538 * 979^20 * 50^20 * 37^20 * 10420652581^69016 * 66531503511^69016 * 147681060461^18322 * 5914252721^18322 := by
    exact_mod_cast growth_lt_nat
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hc

private theorem closing_lt_nat : (2^65 * 979^2140 : ℕ) < 1000^2140 := by decide

theorem closing_lt : (2 : ℝ)^65 * (979/1000 : ℝ)^2140 < 1 := by
  simp only [div_pow]
  field_simp
  have hc : (2^65 * 979^2140 : ℝ) < 1000^2140 := by
    exact_mod_cast closing_lt_nat
  simpa only [mul_assoc, mul_comm, mul_left_comm, one_mul, mul_one, one_pow] using hc

end CapRationalEndpoint

import Prices

/-! Compute the price change at the ranked state attained by the prescribed word. -/
noncomputable section
namespace Channels

def u1 : Fr := ⟨1, 1000⟩
theorem valid1 : u1.good := by unfold Fr.good; decide +kernel
theorem age1 : age 1 = u1.prob := by
  rw [age]
  norm_num [T, p, q, Fr.prob, u1, age]

def u2 : Fr := ⟨499001, 500000⟩
theorem valid2 : u2.good := by unfold Fr.good; decide +kernel
theorem age2 : age 2 = u2.prob := by
  rw [age, age1]
  norm_num [T, p, q, Fr.prob, u2, u1]

def u3 : Fr := ⟨748501, 250000000⟩
theorem valid3 : u3.good := by unfold Fr.good; decide +kernel
theorem age3 : age 3 = u3.prob := by
  rw [age, age2]
  norm_num [T, p, q, Fr.prob, u3, u2]

def u4 : Fr := ⟨124501498001, 125000000000⟩
theorem valid4 : u4.good := by unfold Fr.good; decide +kernel
theorem age4 : age 4 = u4.prob := by
  rw [age, age3]
  norm_num [T, p, q, Fr.prob, u4, u3]

def u5 : Fr := ⟨311252497501, 62500000000000⟩
theorem valid5 : u5.good := by unfold Fr.good; decide +kernel
theorem age5 : age 5 = u5.prob := by
  rw [age, age4]
  norm_num [T, p, q, Fr.prob, u5, u4]

def u6 : Fr := ⟨31063435003747001, 31250000000000000⟩
theorem valid6 : u6.good := by unfold Fr.good; decide +kernel
theorem age6 : age 6 = u6.prob := by
  rw [age, age5]
  norm_num [T, p, q, Fr.prob, u6, u5]

def u7 : Fr := ⟨108720933130246501, 15625000000000000000⟩
theorem valid7 : u7.good := by unfold Fr.good; decide +kernel
theorem age7 : age 7 = u7.prob := by
  rw [age, age6]
  norm_num [T, p, q, Fr.prob, u7, u6]

def u8 : Fr := ⟨7750435754368006996001, 7812500000000000000000⟩
theorem valid8 : u8.good := by unfold Fr.good; decide +kernel
theorem age8 : age 8 = u8.prob := by
  rw [age, age7]
  norm_num [T, p, q, Fr.prob, u8, u7]

def u9 : Fr := ⟨34876308570364508995501, 3906250000000000000000000⟩
theorem valid9 : u9.good := by unfold Fr.good; decide +kernel
theorem age9 : age 9 = u9.prob := by
  rw [age, age8]
  norm_num [T, p, q, Fr.prob, u9, u8]

def u10 : Fr := ⟨1933768597023388110011245001, 1953125000000000000000000000⟩
theorem valid10 : u10.good := by unfold Fr.good; decide +kernel
theorem age10 : age 10 = u10.prob := by
  rw [age, age9]
  norm_num [T, p, q, Fr.prob, u10, u9]

def u11 : Fr := ⟨10635407585329333104388744501, 976562500000000000000000000000⟩
theorem valid11 : u11.good := by unfold Fr.good; decide +kernel
theorem age11 : age 11 = u11.prob := by
  rw [age, age10]
  norm_num [T, p, q, Fr.prob, u11, u10]

def u12 : Fr := ⟨482485900364920662780910016494001, 488281250000000000000000000000000⟩
theorem valid12 : u12.good := by unfold Fr.good; decide +kernel
theorem age12 : age 12 = u12.prob := by
  rw [age, age11]
  norm_num [T, p, q, Fr.prob, u12, u11]

theorem strict_change (v : Table)
    (h : integer v u2 u4 u6 u8 u10 u12 u1 < integer v u4 u2 u6 u8 u10 u12 u1) :
    val v beta < val v (swap beta) := by
  have he : den u2 u4 u6 u8 u10 u12 u1 = den u4 u2 u6 u8 u10 u12 u1 := by decide +kernel
  have hp : (0 : ℝ) < ↑(den u2 u4 u6 u8 u10 u12 u1) := by
    exact_mod_cast (show 0 < den u2 u4 u6 u8 u10 u12 u1 by decide +kernel)
  have hi := (Nat.cast_lt (α := ℝ)).mpr h
  rw [integer_eq v valid2 valid4 valid6 valid8 valid10 valid12 valid1,
    integer_eq v valid4 valid2 valid6 valid8 valid10 valid12 valid1, ← he] at hi
  unfold swap beta
  rw [age2,age4,age6,age8,age10,age12,← age_one,age1]
  exact lt_of_mul_lt_mul_left hi hp.le

theorem advantage : val price beta < val price (swap beta) :=
  strict_change price (by decide +kernel)

end Channels
end

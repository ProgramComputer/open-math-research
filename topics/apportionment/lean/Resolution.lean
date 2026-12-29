import Comparison

/-! The base distribution cannot satisfy all six upper bounds. -/
namespace Apportion

theorem resolution : Claim := by
  rintro ⟨A,valid,house,threshold⟩
  have vp := valid base base_pos
  have hp := house base base_pos
  have h₁ : (1134 : ℝ) * tail (A base 567) first 532 ≤ 72 := by
    have h := from_past vp hp (h := 566) (by decide) first_floor 1
    have hs : seats first base = 1062 := by decide
    have hd : total base = 1134 := by decide
    norm_num [hs,hd] at h
    exact h
  have h₂ : (1134 : ℝ) * tail (A base 567) four 567 ≤ 126 := by
    have h := from_past vp hp (h := 504) (by decide) four_floor 63
    have hs : seats four base = 1132 := by decide
    have hd : total base = 1134 := by decide
    norm_num [hs,hd] at h
    exact h
  have h04 : (1134 : ℝ) * tail (A base 567) T04 281 ≤ 80 := by
    have va := valid w04 positive04
    have hm := threshold base w04 base_pos positive04 567 (by decide)
      T04 favors04 281
    have hle := hm.trans (transfer_tail (va 567 (by decide)) excess04)
    have h := from_past va (house w04 positive04) (h := 559) (by decide) floor04 8
    have hs : seats three w04 = 1124 := by decide
    have hd : total w04 = 1134 := by decide
    norm_num [hs,hd] at h
    exact (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 1134)).trans h
  have h05 : (1134 : ℝ) * tail (A base 567) T05 281 ≤ 80 := by
    have va := valid w05 positive05
    have hm := threshold base w05 base_pos positive05 567 (by decide)
      T05 favors05 281
    have hle := hm.trans (transfer_tail (va 567 (by decide)) excess05)
    have h := from_past va (house w05 positive05) (h := 559) (by decide) floor05 8
    have hs : seats three w05 = 1124 := by decide
    have hd : total w05 = 1134 := by decide
    norm_num [hs,hd] at h
    exact (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 1134)).trans h
  have h14 : (1134 : ℝ) * tail (A base 567) T14 317 ≤ 90 := by
    have va := valid w14 positive14
    have hm := threshold base w14 base_pos positive14 567 (by decide)
      T14 favors14 317
    have hle := hm.trans (transfer_tail (va 567 (by decide)) excess14)
    have h := from_past va (house w14 positive14) (h := 558) (by decide) floor14 9
    have hs : seats three w14 = 1124 := by decide
    have hd : total w14 = 1134 := by decide
    norm_num [hs,hd] at h
    exact (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 1134)).trans h
  have h15 : (1134 : ℝ) * tail (A base 567) T15 317 ≤ 90 := by
    have va := valid w15 positive15
    have hm := threshold base w15 base_pos positive15 567 (by decide)
      T15 favors15 317
    have hle := hm.trans (transfer_tail (va 567 (by decide)) excess15)
    have h := from_past va (house w15 positive15) (h := 558) (by decide) floor15 9
    have hs : seats three w15 = 1124 := by decide
    have hd : total w15 = 1134 := by decide
    norm_num [hs,hd] at h
    exact (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 1134)).trans h
  linarith only [base_bound (vp 567 (by decide)), h₁, h₂, h04, h05, h14, h15]

#print axioms Apportion.resolution
end Apportion

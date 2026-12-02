import IntermediateTailSums

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances

/-- Left of the balance, x is the normalized old coefficient and D the
normalized signed coefficient increment, both relative to the lower center. -/
theorem intermediate_left_charges_from_1000 {l : ℕ} {x D : ℝ} (hx : 0 ≤ x)
    (hX : x ≤ (128/25)*((l:ℝ)+1)) (hD : |D| ≤ 72/100) :
    x*(1/125)^l ≤ windowTail 11 6 1 l ∧
    |-(l:ℝ)*x+D| * (1/125)^l ≤ windowTail 13 24 2 l := by
  have h0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have delta := abs_le.mp hD
  have product := mul_le_mul_of_nonneg_left hX h0
  unfold windowTail
  constructor
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    split_ifs with e
    · subst l; norm_num at hX ⊢; linarith only [hX]
    · rw [pow_one]; linarith only [hX,h0]
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    split_ifs with e
    · subst l
      norm_num at hX ⊢
      exact abs_le.mpr ⟨by linarith only [hX,delta.1],by linarith only [hx,delta.2]⟩
    · exact abs_le.mpr ⟨by nlinarith only [product,delta.1,sq_nonneg (l:ℝ),h0],
        by nlinarith only [mul_nonneg h0 hx,delta.2,sq_nonneg (l:ℝ),h0]⟩

theorem intermediate_left_charges_wider {l : ℕ} {x D : ℝ} (hx : 0 ≤ x)
    (hX : x ≤ (128/25)*((l:ℝ)+1)) (hD : |D| ≤ 67/100) :
    x*(1/125)^l ≤ windowTail 11 6 1 l ∧
    |-(l:ℝ)*x+D| * (1/125)^l ≤ windowTail 13 24 2 l :=
  intermediate_left_charges_from_1000 hx hX (hD.trans (by norm_num))

theorem intermediate_left_charges {l : ℕ} {x D : ℝ} (hx : 0 ≤ x)
    (hX : x ≤ (128/25)*((l:ℝ)+1)) (hD : |D| ≤ 46/100) :
    x*(1/125)^l ≤ windowTail 11 6 1 l ∧
    |-(l:ℝ)*x+D| * (1/125)^l ≤ windowTail 13 24 2 l :=
  intermediate_left_charges_wider hx hX (hD.trans (by norm_num))

/-- The upper center contributes the upper window factor 23/20. At the
first offset the near bounds apply; larger offsets may use the far bounds. -/
theorem intermediate_right_charges_from_1000 {l : ℕ} {x D : ℝ} (hx : 0 ≤ x)
    (hX : x ≤ (128/25)*((l:ℝ)+1)) (hD : |D| ≤ 15*(l:ℝ)*((l:ℝ)+1))
    (first : l=1 → x ≤ 128/25 ∧ |D| ≤ 72/100) :
    ((23/20)*x)*(1/125)^l ≤ windowTail 6 6 1 l ∧
    ((23/20)*|((l:ℝ)+1)*x+D|)*(1/125)^l ≤ windowTail 13 24 2 l := by
  have h0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have bound : |((l:ℝ)+1)*x+D| ≤ ((l:ℝ)+1)*x+|D| := by
    simpa only [abs_of_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ l+1) hx)] using
      (abs_add_le (((l:ℝ)+1)*x) D)
  have prod := mul_le_mul_of_nonneg_left hX (by positivity : (0:ℝ) ≤ l+1)
  unfold windowTail
  constructor
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    split_ifs with e
    · linarith only [(first e).1]
    · rw [pow_one]; linarith only [hX,h0]
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    split_ifs with e
    · have hf := first e
      subst l
      norm_num at bound
      linarith only [bound,hf.1,hf.2]
    · nlinarith only [bound,prod,hD,sq_nonneg (l:ℝ),h0]

theorem intermediate_right_charges_wider {l : ℕ} {x D : ℝ} (hx : 0 ≤ x)
    (hX : x ≤ (128/25)*((l:ℝ)+1)) (hD : |D| ≤ 15*(l:ℝ)*((l:ℝ)+1))
    (first : l=1 → x ≤ 128/25 ∧ |D| ≤ 67/100) :
    ((23/20)*x)*(1/125)^l ≤ windowTail 6 6 1 l ∧
    ((23/20)*|((l:ℝ)+1)*x+D|)*(1/125)^l ≤ windowTail 13 24 2 l :=
  intermediate_right_charges_from_1000 hx hX hD (fun e => ⟨(first e).1,(first e).2.trans (by norm_num)⟩)

theorem intermediate_right_charges {l : ℕ} {x D : ℝ} (hx : 0 ≤ x)
    (hX : x ≤ (128/25)*((l:ℝ)+1)) (hD : |D| ≤ 15*(l:ℝ)*((l:ℝ)+1))
    (first : l=1 → x ≤ 128/25 ∧ |D| ≤ 46/100) :
    ((23/20)*x)*(1/125)^l ≤ windowTail 6 6 1 l ∧
    ((23/20)*|((l:ℝ)+1)*x+D|)*(1/125)^l ≤ windowTail 13 24 2 l :=
  intermediate_right_charges_wider hx hX hD (fun e => ⟨(first e).1,(first e).2.trans (by norm_num)⟩)

#print axioms intermediate_left_charges
#print axioms intermediate_right_charges
end OpenMathResearch.LongCycleExcedances

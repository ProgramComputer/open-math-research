import TransferStatement

/-! Likelihood-ratio comparisons of nonnegative coefficient rows.
The intermediate row in transitivity must contain a positive entry. -/

namespace Transfer

variable {K : Type} [CommSemiring K] [LinearOrder K] {a b c : Row K}

def Live (a : Row K) : Prop := ∃ i, 0 < a i

theorem Rel.refl (a : Row K) : Rel a a := by
  intro i j _
  exact (mul_comm _ _).le

theorem Rel.zero_left (a : Row K) : Rel 0 a := by
  intro i j _
  simp

theorem Rel.zero_right (a : Row K) : Rel a 0 := by
  intro i j _
  simp

theorem Rel.step (h : Rel a b) : Rel (shift a) (shift b) := by
  intro i j hij
  exact h (i - 1) (j - 1) (by omega)

theorem Live.step (h : Live a) : Live (shift a) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by simpa [shift] using hi⟩

variable [IsStrictOrderedRing K]

theorem Rel.add_left (h : Rel a c) (g : Rel b c) : Rel (a + b) c := by
  intro i j hij
  simp only [Pi.add_apply, add_mul]
  exact add_le_add (h i j hij) (g i j hij)

theorem Rel.add_right (h : Rel a b) (g : Rel a c) : Rel a (b + c) := by
  intro i j hij
  simp only [Pi.add_apply, mul_add]
  exact add_le_add (h i j hij) (g i j hij)

theorem Live.wt (h : Live a) {x : K} (hx : 0 < x) : Live (Transfer.wt x a) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, mul_pos hx hi⟩

variable [CanonicallyOrderedAdd K]

theorem Rel.wt_left (h : Rel a b) (x : K) : Rel (wt x a) b := by
  intro i j hij
  simp only [wt, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i j hij) zero_le

theorem Rel.wt_right (h : Rel a b) (x : K) : Rel a (wt x b) := by
  intro i j hij
  simp only [wt]
  rw [mul_left_comm (a j) x, mul_left_comm (a i) x]
  exact mul_le_mul_of_nonneg_left (h i j hij) zero_le

theorem Live.add_left (h : Live a) (b : Row K) : Live (a + b) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.trans_le (le_add_of_nonneg_right zero_le)⟩

theorem Live.add_right (h : Live b) (a : Row K) : Live (a + b) := by
  rw [add_comm]
  exact h.add_left a

omit [IsStrictOrderedRing K] in
theorem row_zero (h : ¬ Live a) : a = 0 := by
  funext i
  exact le_antisymm (le_of_not_gt (fun hi => h ⟨i, hi⟩)) zero_le

/-- A positive cross entry forces both entries on the opposite diagonal positive. -/
private theorem across (h : Rel a b) {i j : ℤ} (hij : i < j)
    (ha : 0 < a j) (hb : 0 < b i) : 0 < a i ∧ 0 < b j := by
  have hk := (mul_pos ha hb).trans_le (h i j hij)
  constructor
  · apply lt_of_le_of_ne zero_le
    intro hz
    rw [← hz, zero_mul] at hk
    exact lt_irrefl _ hk
  · apply lt_of_le_of_ne zero_le
    intro hz
    rw [← hz, mul_zero] at hk
    exact lt_irrefl _ hk

theorem Rel.trans (h : Rel a b) (g : Rel b c) (hb : Live b) : Rel a c := by
  intro i j hij
  by_cases ha : a j = 0
  · rw [ha, zero_mul]
    exact zero_le
  by_cases hc : c i = 0
  · rw [hc, mul_zero]
    exact zero_le
  have hap : 0 < a j := lt_of_le_of_ne zero_le (Ne.symm ha)
  have hcp : 0 < c i := lt_of_le_of_ne zero_le (Ne.symm hc)
  obtain ⟨k, hk⟩ := hb
  have hi : 0 < b i := by
    rcases lt_or_ge i k with hik | hki
    · exact (across g hik hk hcp).1
    · have hj := (across h (hki.trans_lt hij) hap hk).2
      exact (across g hij hj hcp).1
  have hj := (across h hij hap hi).2
  apply (mul_le_mul_iff_right₀ (mul_pos hi hj)).mp
  calc
    _ = (a j * b i) * (b j * c i) := by ac_rfl
    _ ≤ (a i * b j) * (b i * c j) := mul_le_mul (h i j hij) (g i j hij) zero_le zero_le
    _ = _ := by ac_rfl

end Transfer

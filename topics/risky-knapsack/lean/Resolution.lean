import Price

noncomputable section
namespace Risky

/-- Recover the reward with box constraints at the larger budget. -/
theorem fractional {n : ℕ} (G : Game n) {b : Fin n → ℝ}
    (h : G.Outcome Finset.univ 1 b) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∑ i, G.cost i * y i) ≤ 1 + Real.exp (-1) ∧ G.reward b = G.gain y := by
  have hb (i) : 0 ≤ b i ∧ b i ≤ G.chance i := by
    have t := G.retention h le_rfl i
    exact ⟨t.1, t.2.2 (Finset.mem_univ i)⟩
  refine ⟨fun i => b i / G.chance i, ?_, ?_, ?_⟩
  · intro i
    refine ⟨div_nonneg (hb i).1 (G.chance_nn i), ?_⟩
    rcases (G.chance_nn i).eq_or_lt with e | e
    · dsimp only
      rw [← e, div_zero]
      exact zero_le_one
    exact (div_le_one e).mpr (hb i).2
  · have ht := G.retained_price h zero_le_one le_rfl
    have e : G.already Finset.univ = 0 := by simp [Game.already]
    rw [e, initial] at ht
    apply le_trans _ ht
    apply Finset.sum_le_sum
    intro i _
    apply le_of_eq
    unfold Game.price
    ring
  · unfold Game.reward Game.gain
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : G.chance i = 0
    · have z := le_antisymm ((hb i).2.trans e.le) (hb i).1
      dsimp only
      rw [z, zero_div, mul_zero, mul_zero]
    rw [mul_assoc, mul_div_cancel₀ _ e]

theorem resolution : Claim := by
  intro n G b h
  obtain ⟨y, hy, hcost, eq⟩ := fractional G h
  let C := 1 + Real.exp (-1)
  have hc : 1 ≤ C := le_add_of_nonneg_right (Real.exp_pos _).le
  have hp : 0 < C := zero_lt_one.trans_le hc
  let x := fun i => y i / C
  have hx (i) : 0 ≤ x i ∧ x i ≤ 1 :=
    ⟨div_nonneg (hy i).1 hp.le, (div_le_one hp).mpr ((hy i).2.trans hc)⟩
  have he (f : Fin n → ℝ) : (∑ i, f i * x i) = (∑ i, f i * y i) / C := by
    simp only [x, ← mul_div_assoc, Finset.sum_div]
  have heq : G.reward b = C * G.gain x := by
    rw [eq]
    unfold Game.gain
    rw [he (fun i => G.value i * G.chance i), mul_div_cancel₀ _ hp.ne']
  refine ⟨x, ⟨hx, ?_⟩, heq.le, heq.le.trans (mul_le_mul_of_nonneg_right factor ?_)⟩
  · rw [he]
    exact (div_le_one hp).mpr hcost
  · apply Finset.sum_nonneg
    exact fun i _ => mul_nonneg (mul_nonneg (G.val_nonneg i) (G.chance_nn i)) (hx i).1

#print axioms Risky.resolution

end Risky
end

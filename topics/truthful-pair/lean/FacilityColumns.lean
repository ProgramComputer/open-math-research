import FacilitySlack

noncomputable section
namespace TwoFacility

set_option maxHeartbeats 5000000

lemma column_bounds (a b c n : ℕ) (hc : 1 ≤ c) (hn : 3 ≤ n) (he : n = a + b + c) :
    singletonCol a b c ≤ halfFactor n * mass a b c ∧
    doubleCol a b c ≤ halfFactor n * mass a b c := by
  rcases lt_or_ge n 6 with h | h
  · subst n
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    have hc' : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases ha with h1|h1|h1|h1|h1 <;> subst a <;>
      rcases hb with h2|h2|h2|h2|h2 <;> subst b <;>
      rcases hc' with h3|h3|h3|h3|h3 <;> subst c <;>
      first | omega | norm_num [singletonCol, doubleCol, mass, serialWeight,
        pairWeight, halfFactor, high, low]
  · have hn' : (n : ℝ) = (a : ℝ) + b + c := by exact_mod_cast he
    have h6 : (6 : ℝ) ≤ (a : ℝ) + b + c := by rw [← hn']; exact_mod_cast h
    have h1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hs := allowance_le h a b c (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) hn'
    constructor
    · linarith only [hs, singleton_slack a b c (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1 h6]
    · linarith only [hs, double_slack a b c (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1]

end TwoFacility
end

import ScalarMix
import ScalarQuestion

/-! From local subgradient inequalities to a bound on the whole network. -/
namespace Gossip
noncomputable section
variable {N : ℕ}

theorem feedback_abs {M : Mat N} {e : ℝ} {l : Stream N} {c : Feedback N}
    (hl : Legal M e l c) (t : ℕ) (i : Fin N) : |c t i| ≤ 1 := by
  obtain ⟨_, lip, sub⟩ := hl t i
  let x := play M e c t i
  have hplus := lip (x+1) x
  have hminus := lip (x-1) x
  rw [show x+1-x = 1 by ring, abs_one] at hplus
  rw [show x-1-x = -1 by ring, abs_neg, abs_one] at hminus
  rw [abs_le]
  constructor
  · have h := sub (x+1)
    change l t i x - c t i * (x+1-x) ≤ _ at h
    linarith only [h, (abs_le.mp hplus).2]
  · have h := sub (x-1)
    change l t i x - c t i * (x-1-x) ≤ _ at h
    linarith only [h, (abs_le.mp hminus).2]

private theorem local_cost {M : Mat N} {e : ℝ} {l : Stream N} {c : Feedback N}
    (hl : Legal M e l c) (t : ℕ) (u y E : ℝ) (hd : ∀ i, |play M e c t i - y| ≤ E)
    (i j : Fin N) :
    l t j (play M e c t i) - l t j u ≤ 3*E + c t j * (u-y) := by
  obtain ⟨_, lip, sub⟩ := hl t j
  let x := play M e c t
  have hdist : |x i - x j| ≤ E + E := by
    refine (abs_sub_le (x i) y (x j)).trans (add_le_add (hd i) ?_)
    rw [abs_sub_comm]
    exact hd j
  have hdif := (abs_le.mp ((lip (x i) (x j)).trans hdist)).2
  have hgrad : c t j * (y - x j) ≤ E := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (feedback_abs hl t j)).trans (hd j)
  have hu := sub u
  change l t j (x j) - c t j * (u - x j) ≤ _ at hu
  change l t j (x i) - _ ≤ _
  linarith only [hdif, hgrad, hu]

private theorem avg_affine_upper [NeZero N] {v w : Vec N} {A B : ℝ}
    (hvw : ∀ i, v i ≤ A + w i * B) : avg v ≤ A + avg w * B := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [avg, avg, div_le_iff₀ hN]
  calc
    _ ≤ ∑ i, (A + w i * B) := Finset.sum_le_sum fun i _ => hvw i
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp

theorem round_cost [NeZero N] {M : Mat N} {e : ℝ} {l : Stream N} {c : Feedback N}
    (hl : Legal M e l c) (t : ℕ) (u y E : ℝ) (hd : ∀ i, |play M e c t i - y| ≤ E) :
    cost (l t) (play M e c t) u ≤ 3*E + avg (c t) * (u-y) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [cost, avg, div_le_iff₀ hN]
  calc
    _ ≤ ∑ _i : Fin N, (3 * E + avg (c t) * (u-y)) :=
      Finset.sum_le_sum fun i _ => avg_affine_upper (local_cost hl t u y E hd i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end
end Gossip

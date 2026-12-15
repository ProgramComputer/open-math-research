import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Gain

/-- A uniform bound for the accumulated state and error costs, obtained by
adding a multiple of the contracting error storage to the state storage. -/
theorem accumulate (a P L g₁ g₂ g₃ ρ B : ℝ) (ha : 0 < a) (hp : 0 ≤ P) (hl : 0 ≤ L)
    (h1 : 0 < g₁) (h2 : 0 < g₂) (h3 : 0 < g₃) (hr : 0 ≤ ρ) (hr1 : ρ < 1) (hb : 0 < B) :
    ∃ C G : ℝ, 0 < C ∧ 0 < G ∧ ∀ (s e v Y O : ℕ → ℝ),
      (∀ t, 0 ≤ s t) → (∀ t, 0 ≤ e t) → (∀ t, 0 ≤ v t) → (∀ t, 0 ≤ Y t) →
      (Y 0 ≤ B * (s 0 + e 0)) → (∀ t, g₁ * e t ≤ O t) → (∀ t, O t ≤ g₂ * e t) →
      (∀ t, O (t+1) ≤ ρ * O t + g₃ * v t) →
      (∀ t, Y (t+1) - Y t ≤ -a * s t + P * e t + L * v t) →
      ∀ K : ℕ, (∑ t ∈ Finset.range (K+1), (s t + e t)) ≤
        C * (s 0 + e 0) + G * ∑ t ∈ Finset.range (K+1), v t := by
  -- The contraction estimate only needs the upper bound on ρ.
  have _ := hr
  let q := (P + a) / ((1 - ρ) * g₁)
  have hd : 0 < 1 - ρ := sub_pos.mpr hr1
  have hq : 0 < q := div_pos (add_pos_of_nonneg_of_pos hp ha) (mul_pos hd h1)
  have hcancel : q * ((1 - ρ) * g₁) = P + a := div_mul_cancel₀ _ (mul_pos hd h1).ne'
  refine ⟨(B + q * g₂) / a, (L + q * g₃) / a, by positivity, by positivity, ?_⟩
  intro s e v Y O hs he _hv hY hinit hlo hup hO hstep K
  let W (t : ℕ) := Y t + q * O t
  have hW (t : ℕ) : 0 ≤ W t :=
    add_nonneg (hY t) (mul_nonneg hq.le ((mul_nonneg h1.le (he t)).trans (hlo t)))
  have hW0 : W 0 ≤ (B + q * g₂) * (s 0 + e 0) := by
    unfold W
    linarith only [hinit, mul_le_mul_of_nonneg_left (hup 0) hq.le,
      mul_nonneg (mul_pos hq h2).le (hs 0)]
  have decrease (t : ℕ) :
      W (t+1) - W t ≤ -a * (s t + e t) + (L + q * g₃) * v t := by
    have heq : q * ((1 - ρ) * g₁) * e t = (P + a) * e t := by rw [hcancel]
    unfold W
    linarith only [heq, hstep t, mul_le_mul_of_nonneg_left (hO t) hq.le,
      mul_le_mul_of_nonneg_left (hlo t) (mul_pos hq hd).le]
  have total (n : ℕ) :
      a * (∑ t ∈ Finset.range n, (s t + e t)) + W n ≤
        W 0 + (L + q * g₃) * ∑ t ∈ Finset.range n, v t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [ih, decrease n]
  rw [div_mul_eq_mul_div _ a, div_mul_eq_mul_div _ a, ← add_div, le_div_iff₀ ha]
  linarith only [total (K+1), hW (K+1), hW0]

end Gain

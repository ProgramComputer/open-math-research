import GainQuestion
import GainOptimizer
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Gain.Example

private theorem forced (n : ℕ) (hn : 0 < n) (x z : ℕ → State) (u : ℕ → ℕ → Input)
    (h : ClosedLoop (n+1) x z u (impulse n)) (hx : x 0 = (0,0)) (hz : z 0 = (0,0)) :
    (z 1).2 ∉ domain ∧ (u 1 0 : ℝ) = 1 ∧ sigma (x 2) = 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu := h.2.1 0
  rw [hz] at hu
  have hz0 := first_zero n (u 0) hu
  have xx : x 1 = (0,0) := by
    rw [show 1 = 0+1 from rfl, h.2.2.1 0, hx]
    norm_num [step, fp, hz0, signal]
  have zz : z 1 = (0,3/(n:ℝ)) := by
    change z (0+1) = (0,3/(n:ℝ))
    rw [h.2.2.2 0, hz, hx]
    norm_num [observe, step, output, signal, fp, impulse, hz0]
    field_simp
  have he := h.2.1 1
  rw [zz] at he
  have one := first_full n (3/n) (by positivity) (mul_div_cancel₀ _ hn'.ne') (u 1) he
  refine ⟨?_, one, ?_⟩
  · rw [zz]
    exact fun ha => (by positivity : (0:ℝ) < 3/n).not_ge ha.2
  · rw [show 2 = 1+1 from rfl, h.2.2.1 1, xx]
    norm_num [sigma, ref, step, fp, one, signal]

theorem lower (n : ℕ) (hn : 0 < n) (x z : ℕ → State) (u : ℕ → ℕ → Input)
    (h : ClosedLoop (n+1) x z u (impulse n)) (hx : x 0 = (0,0)) (hz : z 0 = (0,0)) :
    (z 1).2 ∉ domain ∧ (u 1 0 : ℝ) = 1 ∧ sigma (x 2) = 1 ∧
    ∀ C G, Bound x z (impulse n) C G 2 → (n : ℝ)^2 / 4 ≤ G := by
  obtain ⟨hout,hu,hx2⟩ := forced n hn x z u h hx hz
  refine ⟨hout,hu,hx2,?_⟩
  intro C G hB
  have he (t) : 0 ≤ err (x t) (z t) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs (t) : 0 ≤ sigma (x t) := sq_nonneg _
  have hi : sigma (x 0) + err (x 0) (z 0) = 0 := by
    norm_num [hx,hz,sigma,err,ref]
  have h1 : 1 ≤ G * ((-2 : ℝ)/(n:ℝ))^2 := by
    unfold Bound at hB
    norm_num [Finset.sum_range_succ, hi, impulse] at hB
    linarith only [hB, hx2, he 1, he 2, hs 1]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp at h1
  linarith only [h1]

end Gain.Example

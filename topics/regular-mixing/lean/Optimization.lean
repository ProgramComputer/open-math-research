import Residual
import Envelope

noncomputable section
namespace Mixing
open Finset

variable {a b t A B l : ℝ}

lemma truncate (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b) (hb1 : b < 1) :
    Tight t (fun w n => -acc (totalW a b 0 w) n) := by
  let r := (max a b+1)/2
  have hm := max_lt ha1 hb1
  have hr : a ≤ r := by unfold r; linarith [le_max_left a b]
  have hs : b < r := by unfold r; linarith [le_max_right a b]
  have hr0 : 0 < r := hb.trans_lt hs
  have hr1 : r < 1 := by unfold r; linarith
  let c := 1/(r-b)
  have hp : 0 < c := div_pos zero_lt_one (sub_pos.mpr hs)
  have hc : c*(r-b) = 1 := div_mul_cancel₀ _ (sub_pos.mpr hs).ne'
  have h := residuals ha hb hr hs.le hr1.le hp.le hc
  let F (k : ℕ) : Score := fun w n => -acc (totalW a b k w) n
  intro ε he
  have down (k : ℕ) (hk : Touch t (F k) ε) : Touch t (F 0) ε := by
    induction k with
    | zero => exact hk
    | succ k ih =>
      have h0 := window_touch ha hb ht ht' k
      have h1 : 0 ≤ (1-a)*(1-b)^2 := mul_nonneg (sub_nonneg.mpr ha1.le) (sq_nonneg _)
      have h2 := hk.add (h0.scale h1)
      rw [mul_zero, add_zero] at h2
      apply ih
      apply h2.of_close (B := (1+c)*r^k+(1+c)*r^k)
      intro w n
      unfold F
      rw [window_telescopes a b k w n]
      have h3 := abs_le.mp (h k w n).1
      have h4 := abs_le.mp (h k w 0).1
      rw [abs_le]
      constructor <;> linarith
  let M := 1+c+c*c
  have hM : 0 < 2*M := by unfold M; positivity
  obtain ⟨k, hsmall⟩ := small_power hr0 hr1 (div_pos he hM)
  apply down k
  have hu (w : Policy) (n : ℕ) : |F k w n| ≤ n*(M*r^k) := by
    unfold F
    rw [abs_neg]
    exact acc_bound (fun i => (h k w i).2) n
  apply (tail_touch hu t).mono
  linarith [(lt_div_iff₀ hM).mp hsmall]

lemma increasing_wins (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hl : 0 < l) : Wins (money a b A B l 0) Mechanical := by
  apply wins_of_tight
  intro t ht ht' ε he
  have hf := truncate ht ht' ha ha1 hb hb1 (ε/l) (div_pos he hl)
  have hu := (linear_touch ht ht' (A+l-B) B).add (hf.scale hl.le)
  rw [zero_add, mul_div_cancel₀ _ hl.ne'] at hu
  have eq : money a b A B l 0 = fun w n =>
      (A+l-B)*X w n + n*B + l*(-acc (totalW a b 0 w) n) := by
    funext w n
    exact money_windows a b A B l w n
  rw [eq]
  exact hu

end Mixing
end

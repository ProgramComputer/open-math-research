import Bounds
import Mathlib.Tactic.Ring

/-! A bounded potential converts the waiting delay into a one-step estimate. -/
noncomputable section
namespace EV

def V (s : State) : ℤ := 3 * ((min s.q 7 : ℕ) : ℤ) - 2 * (s.b : ℤ)

def credit (s : State) (r p : ℕ) : ℤ :=
  if s.q ≤ 6 then
    1 + 2 * (1 - (r : ℤ)) + ((p : ℤ) - 2) * ((s.q : ℤ) - s.b)
  else 2

set_option maxHeartbeats 1400000 in
lemma drift (s : State) (hs : Good s) (a : Move) (ha : legal true s a)
    (r p : ℕ) (hr : r ≤ 1) (hp : p = 1 ∨ p = 3) :
    V s + credit s r p ≤ (s.q : ℤ) + (p : ℤ) * ((a.k - a.w : ℕ) : ℤ) + V (step s r a) := by
  obtain ⟨hq,hb⟩ := hs
  obtain ⟨hk,hw,hg⟩ := ha
  have h := hg rfl
  rcases hp with rfl | rfl <;>
    norm_num [credit,V,step] <;> split <;> omega

lemma mean_credit (s : State) :
    (credit s 0 1 : ℝ) + credit s 0 3 + credit s 1 1 + credit s 1 3 = 8 := by
  by_cases h : s.q ≤ 6 <;> norm_num [credit,h] <;> ring

variable (P : Policy true)

def F (n : ℕ) (l : History) (s : State) : ℝ :=
  future P queue n l s + future P grid n l s

lemma lower_one (n : ℕ) (ih : ∀ l s, Good s →
    (n : ℝ) * 2 + V s - 21 ≤ F P n l s)
    (l : History) (s : State) (hs : Good s)
    (r p : ℕ) (hr : r ≤ 1) (hp : p = 1 ∨ p = 3) :
    (n : ℝ) * 2 + V s - 21 + credit s r p ≤
    period P queue (future P queue n) l s r p +
    period P grid (future P grid n) l s r p := by
  unfold period
  dsimp only
  rw [← Finset.sum_add_distrib]
  simp only [← mul_add]
  apply mean_lower
  intro a ha
  have h : (V s : ℝ) + credit s r p ≤ queue s p a + grid s p a + V (step s r a) := by
    unfold queue grid
    exact_mod_cast drift s hs a ha r p hr hp
  have hh := ih ((s,r,p,a)::l) _ (step_good s r a)
  unfold F at hh
  linarith only [h,hh]

lemma future_lower (n : ℕ) : ∀ l s, Good s →
    (n : ℝ) * 2 + V s - 21 ≤ F P n l s := by
  induction n with
  | zero =>
    intro l s _
    have hV : V s ≤ 21 := by unfold V; omega
    have hr : (V s : ℝ) ≤ 21 := by exact_mod_cast hV
    simp only [F, future,Nat.cast_zero]
    linarith
  | succ n ih =>
    intro l s hs
    have h := lower_one P n ih l s hs
    simp only [F, future, Nat.cast_succ]
    linarith only [mean_credit s, h 0 1 (by decide) (by decide),
      h 0 3 (by decide) (by decide), h 1 1 (by decide) (by decide), h 1 3 (by decide) (by decide)]

lemma greedy_bound (n : ℕ) :
    (n : ℝ) * 2 - 22 ≤ amount P queue n + amount P grid n := by
  cases n with
  | zero => norm_num [amount]
  | succ n =>
    have h := lower_one P n (future_lower P n) [] ⟨1,0⟩ (by constructor <;> decide)
      0 1 (by decide) (by decide)
    norm_num [V,credit] at h
    rw [amount,amount,Nat.cast_succ]
    linarith

end EV

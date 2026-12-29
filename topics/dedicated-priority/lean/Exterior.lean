import Certificate

namespace Dedicated

theorem legal_w (x : State) : legal x (witness x) := by
  by_cases hx : small x
  · exact (cube x hx).1
  simp [witness, hx, legal, idle, common]

theorem lo_le (x : State) : lo x ≤ 14000 := by
  by_cases hx : small x
  · exact (cube x hx).2.2.1
  simp [lo, hx]

theorem hi_le (x : State) : hi x ≤ cap x := by
  by_cases hx : small x
  · exact (cube x hx).2.1
  simp [hi, hx]

theorem low (x : State) (a : Action) (h : legal x a) :
    111003 * lo x ≤ num x a lo := by
  by_cases hx : small x
  · exact (cube x hx).2.2.2.2 a.1 a.2.1 a.2.2 h
  simp [lo,hx]

theorem num_mono (x : State) (a : Action) {f g : State → ℕ}
    (h : ∀ y, f y ≤ g y) : num x a f ≤ num x a g := by
  unfold num weighted
  repeat' first | exact le_rfl | exact h _ | apply Nat.add_le_add | apply Nat.mul_le_mul_left

/-- Even if we ignore the effect of every departure, the additive
allowance of 35 covers the three arrivals. -/
theorem coarse (x : State) (a : Action) :
    num x a cap ≤ 111003 * cap x := by
  have ha : cap (downA x) ≤ cap x := by unfold cap cost downA; simp only; omega
  have hb : cap (downB x) ≤ cap x := by unfold cap cost downB; simp only; omega
  have hc : cap (downC x) ≤ cap x := by unfold cap cost downC; simp only; omega
  have he := congrArg (fun n => n * cap x) (rates a)
  simp only [Nat.add_mul] at he
  have hd : cap (upA x) + cap (upB x) + cap (upC x) = 3 * cap x + 35000 := by
    simp only [cap, cost, upA, upB, upC]
    omega
  have he' : 10000 * cap x = 70000000 * cost x + 350000 := by unfold cap; omega
  have ea := Nat.mul_le_mul_left (rateA a) ha
  have eb := Nat.mul_le_mul_left (rateB a) hb
  have ec := Nat.mul_le_mul_left (rateC a) hc
  unfold num weighted
  simp only [Nat.cast_id]
  rw [hd]
  omega

theorem high (x : State) : num x (witness x) hi ≤ 111003 * hi x := by
  by_cases hx : small x
  · exact (cube x hx).2.2.2.1
  refine (num_mono x (witness x) hi_le).trans ?_
  rw [show hi x = cap x by simp [hi, hx]]
  exact coarse _ _

end Dedicated

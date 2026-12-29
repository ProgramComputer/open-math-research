import Exterior
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Dedicated

/-- Convert the integers of the certificate to the units of the
uniformized, undiscounted one-stage holding cost. -/
def scale (w : State → ℕ) (x : State) : ℝ := 111003 * (w x : ℝ) / 70000000

theorem scaled (w : State → ℕ) (x : State) (a : Action) :
    step x a (scale w) = (num x a w : ℝ) / 70000000 := by
  simp only [step, scale, num, weighted, Nat.cast_id, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

theorem bounded {x : State} {a : Action} {w : State → ℕ}
    (he : num x a w ≤ 111003 * w x) : step x a (scale w) ≤ scale w x := by
  rw [scaled, scale]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast he

theorem mon (x : State) (a : Action) {f g : State → ℝ}
    (h : ∀ y, f y ≤ g y) : step x a f ≤ step x a g := by
  unfold step weighted
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num))
  repeat' first | exact h _ | apply add_le_add |
    apply mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _)

theorem shift (x : State) (a : Action) (f : State → ℝ) (e : ℝ) :
    step x a (fun y => f y - e) = step x a f - (101003/111003) * e := by
  have h : (rateA a : ℝ) + rateB a + rateC a + stay a + 3 = 101003 := by
    exact_mod_cast rates a
  calc
    _ = step x a f - ((rateA a : ℝ) + rateB a + rateC a + stay a + 3) / 111003 * e := by
      unfold step weighted
      ring
    _ = _ := by rw [h]

end Dedicated
end

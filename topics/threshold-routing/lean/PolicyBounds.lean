import Comparison

/-!
The Bellman equation uses a scaled continuation value. We first recover
the one-step value, including the probability of a dummy transition.
Then a finite-horizon comparison charges the initial error only once,
discounted by the full horizon. The competing rule may vary with time.
-/

noncomputable section
namespace Routing.System

variable {M : System} {v w : Table} {g α : ℝ} {t : ℕ}

/-- For a fixed rule, a common upper bound on continuation differences
also bounds the difference after a step, including at the boundary. -/
private theorem step_shift (p : Rule) {i j : ℕ} (h : M.valid i j) {d : ℝ}
    (hd : ∀ x y, M.valid x y → v x y ≤ w x y + d) :
    M.step p v i j ≤ M.step p w i j + d := by
  have ha (hs : i < M.a) := hd (i+1) j ⟨hs,h.2⟩
  have hb (hs : j < M.b) := hd i (j+1) ⟨h.1,hs⟩
  have high_le := (arrive_le (hd i j h) ha hb).1
  have low_le : M.low v (p i j) i j ≤ M.low w (p i j) i j + d := by
    unfold low
    split
    · split
      next hs => linarith only [hb hs]
      split
      next hs => linarith only [ha hs]
      exact hd i j h
    exact hd i j h
  have idle : 0 ≤ (M.a : ℝ) + M.b - i - j := by
    linarith only [(Nat.cast_le (α := ℝ)).mpr h.1, (Nat.cast_le (α := ℝ)).mpr h.2]
  rw [step, step, div_le_iff₀ M.pos, add_mul, div_mul_cancel₀ _ M.pos.ne', rate]
  linarith only [mul_le_mul_of_nonneg_left high_le M.h0,
    mul_le_mul_of_nonneg_left low_le M.l0,
    mul_le_mul_of_nonneg_left (hd _ _ h.decrA) (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_left (hd _ _ h.decrB) (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left (hd _ _ h) idle]

theorem step_of_low_le {p q : Rule} {i j : ℕ}
    (h : M.low v (p i j) i j ≤ M.low v (q i j) i j) :
    M.step p v i j ≤ M.step q v i j := by
  rw [step, step, div_le_div_iff_of_pos_right M.pos]
  linarith only [mul_le_mul_of_nonneg_left h M.l0]

private theorem step_of_bellman (hα : 0 < α)
    (heq : M.Bellman (M.rate * (1 - α) / α) g v)
    {i j : ℕ} (h : M.valid i j)
    (hwin : M.low v (M.threshold t 0 i j) i j = M.forced v i j) :
    M.step (M.threshold t 0) v i j = v i j / α + g / M.rate := by
  have scale : (M.rate * (1 - α) / α + M.rate) * v i j = v i j / α * M.rate := by
    field_simp
    ring
  rw [step, hwin, div_eq_iff M.pos.ne', add_mul, div_mul_cancel₀ _ M.pos.ne', ← scale, rate]
  have eq := heq i j h
  unfold rate at eq
  linarith only [eq]

/-- The scalar sequence c carries the reward offset in the Bellman
equation. A constant c will handle positive discount below one and
a linear c will handle the average criterion. The starting error is
bounded by B uniformly on the grid. -/
theorem total_bounds (hα : 0 < α)
    (heq : M.Bellman (M.rate * (1 - α) / α) g v)
    (hwin : ∀ i j, M.valid i j → M.low v (M.threshold t 0 i j) i j = M.forced v i j)
    (hmax : ∀ i j, M.valid i j → ∀ p : Bool, M.low v p i j ≤ M.forced v i j)
    (c : ℕ → ℝ) (hc : ∀ n, c (n+1) = g / M.rate + α * c n)
    {B : ℝ} (hB : ∀ i j, M.valid i j →
      -B ≤ v i j / α + c 0 ∧ v i j / α + c 0 ≤ B)
    (n i j : ℕ) (h : M.valid i j) :
    v i j / α + c n - α ^ n * B ≤ M.total (M.threshold t) α n i j ∧
    ∀ p : Policy, M.total p α n i j ≤ v i j / α + c n + α ^ n * B := by
  induction n generalizing i j with
  | zero =>
    obtain ⟨lo,hi⟩ := hB i j h
    simp only [total, pow_zero, one_mul]
    constructor
    · linarith only [hi]
    intro _
    linarith only [lo]
  | succ n ih =>
    have win := step_of_bellman hα heq h (hwin i j h)
    constructor
    · have lower := step_shift (v := v)
        (w := fun x y => α * M.total (M.threshold t) α n x y)
        (M.threshold t 0) h (d := α * (α ^ n * B - c n)) (by
          intro x y hxy
          have bound := mul_le_mul_of_nonneg_left (ih x y hxy).1 hα.le
          rw [mul_sub, mul_add, mul_div_cancel₀ _ hα.ne'] at bound
          linarith only [bound])
      rw [win] at lower
      rw [total, hc, pow_succ]
      exact (show _ ≤ M.step (M.threshold t 0)
        (fun x y => α * M.total (M.threshold t) α n x y) i j by linarith only [lower])
    intro p
    let tail : Policy := fun k => p (k+1)
    have upper := step_shift (v := fun x y => α * M.total tail α n x y)
      (w := v) (p 0) h (d := α * (c n + α ^ n * B)) (by
        intro x y hxy
        have bound := mul_le_mul_of_nonneg_left ((ih x y hxy).2 tail) hα.le
        rw [mul_add, mul_add, mul_div_cancel₀ _ hα.ne'] at bound
        linarith only [bound])
    have dom : M.step (p 0) v i j ≤ M.step (M.threshold t 0) v i j :=
      step_of_low_le ((hmax i j h _).trans_eq (hwin i j h).symm)
    rw [win] at dom
    rw [total, hc, pow_succ]
    exact upper.trans (by linarith only [dom])

end Routing.System
end

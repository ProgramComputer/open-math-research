import Sequence
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A bounded bias identifies the expected average reward. The rival's bias
subtracts a multiple of the waiting time so the gain at a trigger pays for
the same increase in average reward at every state. -/

noncomputable section
namespace Channels
open Classical

private theorem blend_bounds {r a b B : ℝ} (hr : 0 < r ∧ r < 1)
    (ha : -B ≤ a ∧ a ≤ B) (hb : -B ≤ b ∧ b ≤ B) :
    -B ≤ r * a + (1 - r) * b ∧ r * a + (1 - r) * b ≤ B := by
  have hs := sub_nonneg.mpr hr.2.le
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.1 hr.1.le, mul_le_mul_of_nonneg_left hb.1 hs]
  · linarith only [mul_le_mul_of_nonneg_left ha.2 hr.1.le, mul_le_mul_of_nonneg_left hb.2 hs]

/-- After subtracting the linear reward and the initial bias, the error
starts at the negative bias. Each further step takes a convex combination
of two errors, so the same bound holds at every horizon. -/
theorem total_error (π : Rule) (V : State → ℝ) (g B : ℝ)
    (hV : ∀ x, Legal x → -B ≤ V x ∧ V x ≤ B)
    (hEq : ∀ x, Legal x → chance x * (1 + V (success π x)) +
      (1 - chance x) * V (failure x) = g + V x) (n : ℕ) (x : State) (hx : Legal x) :
    -B ≤ total π n x - ↑n * g - V x ∧ total π n x - ↑n * g - V x ≤ B := by
  induction n generalizing x with
  | zero =>
    rw [total, Nat.cast_zero, zero_mul, sub_zero, zero_sub]
    constructor <;> linarith only [(hV x hx).1, (hV x hx).2]
  | succ n ih =>
    have step :
        total π (n + 1) x - ↑(n + 1 : ℕ) * g - V x =
          chance x * (total π n (success π x) - ↑n * g - V (success π x)) +
          (1 - chance x) * (total π n (failure x) - ↑n * g - V (failure x)) := by
      rw [total, Nat.cast_succ]
      linarith only [hEq x hx]
    rw [step]
    exact blend_bounds hx.prob (ih _ (hx.next π)) (ih _ hx.fail)

/-- The total differs from the linear reward by at most twice the uniform
bias bound, once for each endpoint. -/
theorem average_of_bias (π : Rule) (V : State → ℝ) (g B : ℝ)
    (hV : ∀ x, Legal x → -B ≤ V x ∧ V x ≤ B)
    (hEq : ∀ x, Legal x → chance x * (1 + V (success π x)) +
      (1 - chance x) * V (failure x) = g + V x) : Average π g := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have hsize : 2 * B ≤ (n : ℝ) * ε :=
    (div_le_iff₀ hε).mp (hN.le.trans (Nat.cast_le.2 hn))
  obtain ⟨lo, hi⟩ := total_error π V g B hV hEq n initial start
  constructor
  · linarith only [lo, (hV initial start).1, hsize]
  · linarith only [hi, (hV initial start).2, hsize]

/-- A positive gain at beta pays a positive rate per slot. The rate is
the gain divided by the expected wait from the state after a trigger. -/
theorem improve (V : State → ℝ) (g B : ℝ)
    (hV : ∀ x, Legal x → -B ≤ V x ∧ V x ≤ B)
    (hEq : ∀ x, Legal x → chance x * (1 + V (ranked x)) +
      (1 - chance x) * V (failure x) = g + V x)
    (hGain : V beta < V (swap beta))
    (hJ : ∃ (J : State → ℝ) (M : ℝ), ∀ x, Legal x → 1 ≤ J x ∧ J x ≤ M ∧
      J x = 1 + chance x * (if ranked x = beta then 0 else J (ranked x)) +
        (1 - chance x) * J (failure x)) : Claim := by
  obtain ⟨J, M, wait⟩ := hJ
  have hpos : 0 < J (swap beta) := zero_lt_one.trans_le (wait _ swap_legal).1
  let d := (V (swap beta) - V beta) / J (swap beta)
  have hd : 0 < d := div_pos (sub_pos.mpr hGain) hpos
  have hreset : V (swap beta) - d * J (swap beta) = V beta := by
    unfold d
    rw [div_mul_cancel₀ _ hpos.ne']
    ring
  refine ⟨by norm_num [p, q, μ], start, start_first, ?_, rival, g, g + d,
    average_of_bias greedy V g B hV hEq, ?_, lt_add_of_pos_right g hd⟩
  · intro x hx
    exact ⟨hx.prob.1, hx.prob.2, hx.fail, hx.first, hx.next⟩
  refine average_of_bias rival (fun x => V x - d * J x) (g + d) (B + d * M) ?_ ?_
  · intro x hx
    change -(B + d * M) ≤ V x - d * J x ∧ V x - d * J x ≤ B + d * M
    have hl := mul_nonneg hd.le (zero_le_one.trans (wait x hx).1)
    have hu := mul_le_mul_of_nonneg_left (wait x hx).2.1 hd.le
    constructor <;> linarith only [(hV x hx).1, (hV x hx).2, hl, hu]
  · intro x hx
    change chance x * (1 + (V (success rival x) - d * J (success rival x))) +
      (1 - chance x) * (V (failure x) - d * J (failure x)) =
      g + d + (V x - d * J x)
    have hs : V (success rival x) - d * J (success rival x) =
        V (ranked x) - d * (if ranked x = beta then 0 else J (ranked x)) := by
      rw [rival_step]
      by_cases he : ranked x = beta
      · simp only [ite_eq_left he]
        rw [he, mul_zero, sub_zero]
        exact hreset
      · simp only [ite_eq_right he]
    rw [hs, (wait x hx).2.2]
    linarith only [hEq x hx]

end Channels
end

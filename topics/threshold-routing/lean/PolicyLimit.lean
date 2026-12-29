import PolicyBounds

/-!
Conclude optimality in the exact epsilon formulation of RoutingClaim.
Both error estimates are uniform over all time-dependent policies.
-/

noncomputable section
namespace Routing.System

/-- Only the first epoch contributes at discount zero. The largest
threshold accepts every arrival that fits and earns the maximal reward. -/
theorem optimal_zero (M : System) : M.optimal M.a 0 := by
  intro i j h
  let z : Table := fun _ _ => 0
  have first (p : Policy) (n : ℕ) (hn : 1 ≤ n) :
      M.score p 0 n i j = M.step (p 0) z i j := by
    cases n with
    | zero => omega
    | succ n => simp only [score, zero_ne_one, ite_false, total, zero_mul, z]
  refine ⟨M.step (M.threshold M.a 0) z i j, ?_⟩
  intro ε hε
  refine ⟨1, ?_⟩
  intro n hn
  rw [first _ _ hn]
  refine ⟨sub_le_self _ hε.le, ?_⟩
  intro p
  rw [first _ _ hn]
  apply le_trans _ (le_add_of_nonneg_right hε.le)
  apply step_of_low_le
  have hr := M.q0.trans M.qr.le
  by_cases hb : j < M.b
  · cases p 0 i j <;> simp [low, threshold, hb, z, hr]
  have jb := le_antisymm h.2 (le_of_not_gt hb)
  by_cases ha : i < M.a
  · cases p 0 i j <;> simp [low, threshold, jb, ha, z, hr]
  cases p 0 i j <;> simp [low, threshold, jb, ha, z]

variable {M : System} {v : Table} {g α : ℝ} {t : ℕ}

/-- With positive discount below one, add the constant that absorbs the
Bellman offset. At one, retain the offset as the per-epoch average.
Neither argument requires any normalization of the original table. -/
theorem optimal_of_bellman (hα : 0 < α) (h1 : α ≤ 1)
    (heq : M.Bellman (M.rate * (1 - α) / α) g v)
    (hwin : ∀ i j, M.valid i j → M.low v (M.threshold t 0 i j) i j = M.forced v i j)
    (hmax : ∀ i j, M.valid i j → ∀ p : Bool, M.low v p i j ≤ M.forced v i j) :
    M.optimal t α := by
  rcases h1.eq_or_lt with h | h
  · subst α
    obtain ⟨B, _, hv⟩ := M.bounded v
    have estimates := total_bounds hα heq hwin hmax (fun n => (n : ℝ) * (g / M.rate))
      (by intro n; rw [Nat.cast_succ]; ring) (B := B) (by
        intro x y hxy
        simpa only [Nat.cast_zero, zero_mul, div_one, add_zero] using hv x y hxy)
    intro i j hij
    refine ⟨g / M.rate, ?_⟩
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (2 * B / ε)
    refine ⟨N+1, ?_⟩
    intro n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have size : 2 * B ≤ (n : ℝ) * ε :=
      (div_le_iff₀ hε).mp (hN.le.trans (Nat.cast_le.mpr (by omega)))
    have e := estimates n i j hij
    simp only [div_one, one_pow, one_mul] at e
    simp only [score, ite_true]
    constructor
    · apply (le_div_iff₀ hn').mpr
      linarith only [size, (hv i j hij).1, e.1]
    intro p
    apply (div_le_iff₀ hn').mpr
    linarith only [size, (hv i j hij).2, e.2 p]
  let d := (g / M.rate) / (1 - α)
  have hd : d = g / M.rate + α * d := by
    have cancel : d * (1 - α) = g / M.rate := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    linarith only [cancel]
  obtain ⟨B, hB, hv⟩ := M.bounded (fun x y => v x y / α + d)
  have estimates := total_bounds hα heq hwin hmax (fun _ => d) (fun _ => hd) hv
  intro i j hij
  refine ⟨v i j / α + d, ?_⟩
  intro ε hε
  have pos : 0 < B + 1 := by linarith only [hB]
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos hε pos) h
  refine ⟨N, ?_⟩
  intro n hn
  have small : α ^ n * B ≤ ε := calc
    α ^ n * B ≤ α ^ n * (B + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (pow_nonneg hα.le n)
    _ ≤ ε := (le_div_iff₀ pos).mp ((pow_le_pow_of_le_one hα.le h.le hn).trans hN.le)
  obtain ⟨lo,hi⟩ := estimates n i j hij
  simp only [score, h.ne, ite_false]
  constructor
  · linarith only [lo, small]
  intro p
  linarith only [hi p, small]

end Routing.System
end

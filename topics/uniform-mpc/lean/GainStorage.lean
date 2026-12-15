import GainBounds
import Mathlib.Tactic.Linarith

namespace Gain.Plant
variable {P W U Y : Type} [MetricSpace P] [MetricSpace W] [MetricSpace U] [MetricSpace Y]
    (A : Plant P W U Y)

/-- Testing each Bellman inequality at the regulator input gives one bound
for all horizons. The comparison state on the regulator graph contracts in Vs. -/
theorem estimate
    (hz : ∀ x, value A.step A.loss 0 x = 0)
    (ht : ∀ n x u, value A.step A.loss (n+1) x ≤
      A.loss x u + value A.step A.loss n (A.step x u)) :
    ∃ S : ℝ, 0 < S ∧ ∀ n x, value A.step A.loss n x ≤ S * A.residual x := by
  let K := (A.L / A.lo) / (1 - A.r)
  have hr : 0 < 1 - A.r := sub_pos.mpr A.hr1
  have hK : 0 < K := div_pos (div_pos A.hL A.hlo) hr
  have hscale : K * (1 - A.r) = A.L / A.lo := div_mul_cancel₀ _ hr.ne'
  have bound (n : ℕ) (x : P × W) :
      value A.step A.loss n x ≤ K * A.Vs x.1 (A.px x.2) x.2 := by
    induction n generalizing x with
    | zero =>
      rw [hz]
      exact mul_nonneg hK.le ((mul_nonneg A.hlo.le (sq_nonneg _)).trans (A.sl _ _ _))
    | succ n ih =>
      have hloss : A.loss x (A.pu x.2) ≤ A.L * dist x.1 (A.px x.2) ^ 2 := by
        simpa [loss, sqGap, A.track] using
          A.outLip x.1 (A.px x.2) (A.pu x.2) x.2 x.2
      have hs := mul_le_mul_of_nonneg_left (A.sl x.1 (A.px x.2) x.2)
        (div_pos A.hL A.hlo).le
      rw [← mul_assoc, div_mul_cancel₀ _ A.hlo.ne', ← hscale] at hs
      have hc := A.inc x.1 (A.px x.2) (A.pu x.2) x.2
      rw [A.reg] at hc
      refine (ht n x (A.pu x.2)).trans ?_
      refine (add_le_add (hloss.trans hs) ((ih _).trans
        (mul_le_mul_of_nonneg_left hc hK.le))).trans ?_
      linarith only
  refine ⟨K * A.hi, mul_pos hK A.hhi, ?_⟩
  intro n x
  rw [mul_assoc]
  exact (bound n x).trans (mul_le_mul_of_nonneg_left (A.su _ _ _) hK.le)

/-- Compare detectability against the regulator trajectory. Dividing by
cu + cy makes the two squared discrepancy terms bounded by the stage loss. -/
theorem storage :
    ∃ (V : P × W → ℝ) (B a : ℝ), 0 < B ∧ 0 < a ∧
      (∀ x, 0 ≤ V x) ∧ (∀ x, V x ≤ B * A.residual x) ∧
      (∀ x u, V (A.step x u) - V x ≤ A.loss x u - a * A.residual x) := by
  let d := A.cu + A.cy
  have hd : 0 < d := add_pos A.hcu A.hcy
  have hr : 0 < 1 - A.ro := sub_pos.mpr A.hro1
  refine ⟨fun x => A.Vo x.1 (A.px x.2) x.2 / d, A.oh / d, (1 - A.ro) * A.ol / d,
    div_pos A.hoh hd, div_pos (mul_pos hr A.hol) hd, ?_, ?_, ?_⟩
  · intro x
    exact div_nonneg ((mul_nonneg A.hol.le (sq_nonneg _)).trans (A.lowO _ _ _)) hd.le
  · intro x
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (A.highO _ _ _) hd.le
  · intro x u
    have hc := A.detect x.1 (A.px x.2) u (A.pu x.2) x.2
    rw [A.reg, A.track] at hc
    rw [← sub_div, div_le_iff₀ hd, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hd.ne']
    unfold step loss residual d
    dsimp only
    linarith only [hc, mul_le_mul_of_nonneg_left (A.lowO x.1 (A.px x.2) x.2) hr.le,
      mul_nonneg A.hcu.le (sq_nonneg (dist (A.h x.1 u x.2) A.zero)),
      mul_nonneg A.hcy.le (sq_nonneg (dist u (A.pu x.2)))]

end Gain.Plant

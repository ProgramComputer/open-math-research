import GainQuestion
import GainBellman
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

namespace Gain.Example

theorem solvable : ∀ N z, ∃ u, minimizes step loss N z u := by
  have hp : Continuous (fun a : State × Input => fp a.1.1 a.2) :=
    ((continuous_fst.fst).div_const 2).add (continuous_subtypeVal.comp continuous_snd)
  have w : Continuous (fun a : State × Input => a.1.2) := continuous_fst.snd
  have hf : Continuous (Function.uncurry step) :=
    hp.prodMk (w.max (continuous_const.mul w))
  have hr : Continuous (fun a : State × Input => ref a.1.2) :=
    continuous_const.max (w.min continuous_const)
  have hs : Continuous (Function.uncurry loss) :=
    ((continuous_fst.fst.sub w).pow 2).add
      (((continuous_subtypeVal.comp continuous_snd).sub (hr.div_const 2)).pow 2)
  exact (bellman step loss hf hs).exists_min

/-- Existence of an infinite run of (36), (38) for every finite horizon
and every measurement noise sequence. -/
theorem runs (n : ℕ) (η : ℕ → ℝ) : ∃ x z u,
    ClosedLoop (n+1) x z u η ∧ x 0 = (0,0) ∧ z 0 = (0,0) := by
  let plan := fun z => Classical.choose (solvable (n+1) z)
  let evolve (t : ℕ) (y : State × State) : State × State :=
    (step y.1 (plan y.2 0), observe y.1 y.2 (plan y.2 0) (η t))
  let r : ℕ → State × State := fun t => Nat.rec ((0,0),(0,0)) evolve t
  have hs (t : ℕ) : (r t).1.2 = 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change signal (r t).1.2 = 0
      rw [ih]
      simp [signal]
  refine ⟨fun t => (r t).1, fun t => (r t).2, fun t => plan (r t).2,
    ⟨?_, fun t => Classical.choose_spec (solvable (n+1) (r t).2),
      fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩
  intro t
  change (r t).1.2 ∈ domain
  rw [hs]
  norm_num [domain]

end Gain.Example

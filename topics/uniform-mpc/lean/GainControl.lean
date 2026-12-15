import GainStatement
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real

/-! Full input sequences index finite plans. The cost at horizon j ignores
all entries at or after j. Only an initial state and the inputs are free. -/
namespace Gain
noncomputable section

variable {X U : Type}

def cost (f : X → U → X) (stage : X → U → ℝ) : ℕ → X → (ℕ → U) → ℝ
  | 0, _, _ => 0
  | n+1, x, u => stage x (u 0) + cost f stage n (f x (u 0)) (fun k => u (k+1))

def value (f : X → U → X) (stage : X → U → ℝ) (n : ℕ) (x : X) : ℝ :=
  ⨅ u : ℕ → U, cost f stage n x u

def minimizes (f : X → U → X) (stage : X → U → ℝ) (n : ℕ) (x : X) (u : ℕ → U) : Prop :=
  ∀ v : ℕ → U, cost f stage n x u ≤ cost f stage n x v

end
end Gain

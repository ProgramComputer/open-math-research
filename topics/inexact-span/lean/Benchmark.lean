import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# The conjectured leading term

Zoll and Grimmer, arXiv:2606.01505v2, Conjecture 4.4.
Here m counts all points including the initial point, so m = N + 1.
The choice of real powers gives the continuous convention at q = 0.
-/

noncomputable section

namespace Inexact

open Filter
open scoped Topology

def benchmark (κ D q : ℝ) (m : ℕ) : ℝ :=
  ((1 + q) ^ ((q - 1) / (1 + q)) / q ^ (q / (1 + q))) *
    (κ ^ (1 / (1 + q)) * D ^ (2 / (1 + q))) / (m : ℝ) ^ ((2 - q) / (1 + q))

/-- Uniform finite-horizon factor in the lower bound. -/
def loss (m : ℕ) : ℝ :=
  (1 - 1 / (2 * (m : ℝ))) / (1 + 1 / Real.sqrt m) ^ 2

theorem loss_tendsto_one : Tendsto loss atTop (𝓝 1) := by
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ))) atTop (𝓝 0) :=
    (hcast.const_mul_atTop two_pos).const_div_atTop 1
  have hden : Tendsto (fun m : ℕ => 1 / Real.sqrt m) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hcast).const_div_atTop 1
  have h := (hnum.const_sub 1).div ((hden.const_add 1).pow 2) (by simp)
  simpa only [loss, sub_zero, add_zero, one_pow, div_one] using h

end Inexact

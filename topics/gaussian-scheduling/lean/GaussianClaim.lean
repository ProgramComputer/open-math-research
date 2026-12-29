import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
Independent specification of a counterexample to the global optimality conjecture
in Vasconcelos and Mitra, IEEE TCNS 7 (2020), Remark 3, p. 235.
The two observations are independent standard normal variables.
-/

noncomputable section

open MeasureTheory

namespace Sensor

abbrev Scheduler := ℝ × ℝ → Bool
abbrev Estimator := Bool × ℝ → ℝ × ℝ

/-- Equations (4) and (5). The first sensor has label true. -/
def packet (u : Scheduler) (z : ℝ × ℝ) : Bool × ℝ :=
  (u z, if u z then z.1 else z.2)

/-- Equations (6) and (7). Only the packet is available to the estimator. -/
def loss (u : Scheduler) (e : Estimator) (z : ℝ × ℝ) : ℝ :=
  (z.1 - (e (packet u z)).1) ^ 2 + (z.2 - (e (packet u z)).2) ^ 2

/-- The standard normal density without the constant factor. -/
def weight (x : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * x ^ 2)

def weightedLoss (u : Scheduler) (e : Estimator) (z : ℝ × ℝ) : ℝ :=
  loss u e z * (weight z.1 * weight z.2)

/-- Equation (7) with joint density given by the product of standard normal densities. -/
def risk (u : Scheduler) (e : Estimator) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z : ℝ × ℝ, weightedLoss u e z ∂volume

/-- Equation (11) assigns a tie to sensor one. -/
def maxSchedule (z : ℝ × ℝ) : Bool :=
  if |z.1| ≥ |z.2| then true else false

/-- Equation (12) assigns zero to the unobserved coordinate. -/
def meanEstimate (p : Bool × ℝ) : ℝ × ℝ :=
  if p.1 then (p.2, 0) else (0, p.2)

/-- A strict violation of (8) for the policy pair in Theorem 1.
Both integrability requirements exclude the fallback value of the Bochner integral. -/
def Claim : Prop :=
  ∃ (u : Scheduler) (e : Estimator),
    Measurable u ∧ Measurable e ∧
    Integrable (weightedLoss u e) volume ∧
    Integrable (weightedLoss maxSchedule meanEstimate) volume ∧
    risk u e < risk maxSchedule meanEstimate

end Sensor

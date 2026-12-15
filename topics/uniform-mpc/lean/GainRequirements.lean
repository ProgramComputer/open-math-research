import GainExample

namespace Gain.Example
noncomputable section

/-- Both incremental comparison functions use the same square,
independently of the signal. -/
def V (p z : ℝ) := (p-z)^2

/-- The exosystem comparison function in (35). Only the nonincrease
condition requires both arguments to belong to the invariant domain. -/
def Vw (w v : ℝ) := |w-v|

/-- The assumptions of Theorem 3 specialized to the displayed scalar data.
Inputs are exactly the interval [-1,1], with no plant constraints.
All Lipschitz tests here are global, even for the regulator maps.
The last three inequalities are (37) for all possible current states. -/
structure ValidData : Prop where
  compactW : IsCompact domain
  compactU : IsCompact (Set.Icc (-1 : ℝ) 1)
  signalCont : Continuous signal
  fpCont : Continuous (Function.uncurry fp)
  outputCont : Continuous output
  refCont : Continuous ref
  feedCont : Continuous feed
  feedbackCont : Continuous (id : Input → Input)
  VCont : Continuous (Function.uncurry V)
  VwCont : Continuous (Function.uncurry Vw)
  storeCont : Continuous (Function.uncurry store)
  invariant : ∀ w ∈ domain, signal w ∈ domain
  interior : ∀ w ∈ domain, -1 < feed w ∧ feed w < 1
  regulator : ∀ w ∈ domain,
    fp (ref w) (feed w) = ref (signal w) ∧ output (ref w,w) = 0
  signalBounds : ∀ w v, 1 * |w-v| ≤ Vw w v ∧ Vw w v ≤ 1 * |w-v|
  stable : ∀ w ∈ domain, ∀ v ∈ domain, Vw (signal w) (signal v) ≤ Vw w v
  quadratic : ∀ p z, V p z = |p-z|^2
  increment : ∀ p z u, V (fp p u) (fp z u) ≤ (1/4) * V p z
  detect : ∀ p z u v w, V (fp p u) (fp z v) ≤
    (1/2) * V p z + 2 * (u-v)^2 + (output (p,w) - output (z,w))^2
  signalLip : ∀ w v, |signal w - signal v| ≤ 2 * |w-v|
  refLip : ∀ w v, |ref w - ref v| ≤ |w-v|
  feedLip : ∀ w v, |feed w - feed v| ≤ |w-v| / 2
  fpLip : ∀ p z u v, |fp p u - fp z v| ≤ |p-z|/2 + |u-v|
  outputLip : ∀ x z, (output x - output z)^2 ≤ 2 * err x z
  /-- Absolute distance is the unique nonnegative square root of V. -/
  rootSpec : ∀ p z r : ℝ, (0 ≤ r ∧ r^2 = V p z) ↔ r = |p-z|
  rootCont : Continuous (fun a : ℝ × ℝ => |a.1 - a.2|)
  rootLip : ∀ p z q : ℝ, |(|p-q| - |z-q|)| ≤ |p-z|
  bounds : ∀ x z, err x z ≤ store x z ∧ store x z ≤ 36 * err x z
  decay : ∀ x z u η, store (step x u) (observe x z u η) ≤ store x z / 2 + 9 * η^2
  correction : ∀ x z u η, err (observe x z u η) (step z u) ≤
    (27/4) * store x z + (27/4) * η^2

end
end Gain.Example

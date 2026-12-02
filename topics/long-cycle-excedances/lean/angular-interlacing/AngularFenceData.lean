import Init

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances

/-- The two dyadics enclose the angular sample of the rational angle a/b. -/
structure AngularFence where
  a : Nat
  b : Nat
  m : Nat
  M : Nat
  l : Nat
  d : Nat
  u : Nat
  e : Nat
  deriving DecidableEq

def AngularFence.OK (f : AngularFence) : Bool := decide (
  0 < f.a ∧ 7*f.a ≤ f.b ∧
  f.m*693147181*2*f.a*f.b + 16*10^9*7*f.a^2 ≤ 32*10^9*f.b^2 ∧
  16*10^9*f.b^2 ≤ f.M*693147180*f.a*f.b + 48*10^9*f.a^2 ∧
  f.l^16*2^f.M < 2^(16*f.d) ∧ 2^(16*f.e) < f.u^16*2^f.m)

end OpenMathResearch.LongCycleExcedances

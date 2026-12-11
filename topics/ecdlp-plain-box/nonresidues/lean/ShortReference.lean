import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace BlindIntervalReference

noncomputable section
open Classical

def intervalBound (X : ℕ) : ℕ := (3 * X + 3) / 2

def modelDiscriminant (p : ℕ) (a b : ZMod p) : ZMod p :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

def xCoordinates (p X : ℕ) (a b : ZMod p) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun x =>
    ∃ y : ZMod p, y ^ 2 = (x : ZMod p) ^ 3 + a * (x : ZMod p) + b

def nonresiduesIn (p limit : ℕ) : Finset ℕ :=
  (Finset.Icc 1 limit).filter fun z => ¬ ∃ y : ZMod p, y ^ 2 = (z : ZMod p)

def nonemptinessObstruction : Prop :=
  ∀ p X : ℕ, p.Prime → p % 4 = 3 → 0 < X →
    (∀ a b : ZMod p, modelDiscriminant p a b ≠ 0 → (xCoordinates p X a b).Nonempty) →
    (nonresiduesIn p (intervalBound X)).Nonempty

def upperBoundForSomeModel : Prop :=
  ∀ p X : ℕ, p.Prime → p % 4 = 3 → 0 < X → intervalBound X + 1 < p →
    ∃ a b : ZMod p, modelDiscriminant p a b ≠ 0 ∧
      (xCoordinates p X a b).card ≤ 3 * (nonresiduesIn p (intervalBound X)).card

def admissibleFactorBound (X bound : ℕ) : Prop :=
  ∃ r s : ℤ, -s < -r ∧ -r ≤ 0 ∧ (X : ℤ) + 1 ≤ r + s ∧
    ∀ x : ℕ, x ∈ Finset.Icc 1 X →
      ((x : ℤ) + s).natAbs ≤ bound ∧
      ((x : ℤ) + r).natAbs ≤ bound ∧
      ((x : ℤ) - (r + s)).natAbs ≤ bound

def sharpUnsignedFactorBound : Prop :=
  ∀ X : ℕ, 0 < X → IsLeast {bound | admissibleFactorBound X bound} (intervalBound X)

end

end BlindIntervalReference

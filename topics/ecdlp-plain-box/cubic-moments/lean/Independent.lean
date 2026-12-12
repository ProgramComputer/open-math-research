import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Intervals

namespace BlindInterval

open scoped BigOperators

noncomputable section

def abscissae (X : ℕ) : Finset ℕ := Finset.Icc 1 X

def ordinates (p x : ℕ) (b : ZMod p) [NeZero p] : Finset (ZMod p) := by
  classical exact Finset.univ.filter (fun y => y^2 = (x : ZMod p)^3 + b)

def count (p X : ℕ) (b : ZMod p) [NeZero p] : ℤ :=
  ∑ x ∈ abscissae X, ((ordinates p x b).card : ℤ)

def chiSum (p X : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x ∈ abscissae X, legendreSym p (x : ℤ)

def normalized (p X : ℕ) (b : ZMod p) [NeZero p] : ℤ :=
  count p X b - X

def coefficients (p : ℕ) [NeZero p] : Finset (ZMod p) := by
  classical exact Finset.univ.filter (· ≠ 0)

def moment (p X : ℕ) [NeZero p] : ℤ :=
  ∑ b ∈ coefficients p, (normalized p X b)^2

def normSolutions (p X : ℕ) : Finset (ℕ × ℕ) :=
  ((abscissae X) ×ˢ (abscissae X)).filter
    (fun xy => xy.1 < xy.2 ∧ xy.1^2 + xy.1 * xy.2 + xy.2^2 = p)

def indicator (p X : ℕ) : ℤ :=
  if (normSolutions p X).Nonempty then 1 else 0

def residueIndicator (p : ℕ) : ℤ := if p % 3 = 1 then 1 else 0

def RangeMoment : Prop :=
  ∀ (p X : ℕ) [Fact p.Prime], 3 < p → X ≤ p.sqrt →
    moment p X + (chiSum p X)^2 = p * ((X : ℤ) + 2 * indicator p X) - (X : ℤ)^2

def CriticalMoment : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    moment p p.sqrt + (chiSum p p.sqrt)^2 =
      p * ((p.sqrt : ℤ) + 2 * residueIndicator p) - (p.sqrt : ℤ)^2

def NormClassification : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    (normSolutions p p.sqrt).card = if p % 3 = 1 then 1 else 0

def CriticalCollisions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ u ∈ abscissae p.sqrt, ∀ v ∈ abscissae p.sqrt,
      (u ≠ v ∧ (u : ZMod p)^3 = (v : ZMod p)^3) ↔
      (u, v) ∈ normSolutions p p.sqrt ∨ (v, u) ∈ normSolutions p p.sqrt

def sexticBad (p X D : ℕ) (b : ZMod p) [NeZero p] : Finset (ZMod p) := by
  classical
  exact (coefficients p).filter (fun u => (D : ℤ)^2 ≤ (normalized p X (b * u^6))^2)

def SexticTail : Prop :=
  ∀ (p X D : ℕ) [Fact p.Prime], 3 < p → X ≤ p.sqrt →
    ∀ b : ZMod p, b ≠ 0 →
    (D : ℤ)^2 * (sexticBad p X D b).card ≤
      6 * (p * ((X : ℤ) + 2 * indicator p X) - (X : ℤ)^2 - (chiSum p X)^2)

end

end BlindInterval

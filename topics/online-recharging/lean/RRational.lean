import RQuestion

/-! Independent specification of the rational witness property. -/
noncomputable section
namespace Recharge

def HasRat (x : ℝ) : Prop := ∃ a : ℚ, (a : ℝ) = x
def RationalPath (p : Box) (x : Path) := ∀ i, i < p.n → HasRat (x i)

structure RationalData (p : Box) : Prop where
  capacity : HasRat p.B
  lo : RationalPath p p.lo
  hi : RationalPath p p.hi
  rate : RationalPath p p.r
  charge : RationalPath p p.charge
  release : RationalPath p p.release

/-- Rational data admit a rational threshold and a rational forcing path.
The optimal policy takes rational actions on rational input prefixes. -/
def RationalOptimum : Prop :=
  ∀ p : Box, RationalData p → ∀ g : Goal, ∃ (v : ℚ) (d : Path),
    Allowed p d ∧ RationalPath p d ∧ IsLeast {c | Possible p g c} (v : ℝ) ∧
    (∀ c, Possible p g c ↔ Chain p g d c) ∧
    Wins p g v (policy p g v) ∧
    ∀ x : Path, ∀ i, i < p.n → (∀ j, j ≤ i → HasRat (x j)) →
      HasRat (policy p g v x i)

end Recharge

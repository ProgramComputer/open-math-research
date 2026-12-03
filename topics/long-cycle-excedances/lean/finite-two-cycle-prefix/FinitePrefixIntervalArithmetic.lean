import Init

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.FinitePrefix

/-- Integer lower bound for the signed polynomial on the given dyadic interval.
The result is scaled by the common denominator to the power of the row length. -/
def lowerInterval (a b bits : Nat) : Bool → List Nat → Int
  | _, [] => 0
  | negative, c :: row =>
    let v := lowerInterval a b bits (!negative) row
    let coefficient := if negative then -(Int.ofNat c) else Int.ofNat c
    (coefficient <<< (bits * (row.length + 1))) + min (Int.ofNat a * v) (Int.ofNat b * v)

/-- The tail ratio is at most one half and twice the first omitted term is
strictly below the signed interval bound. -/
def intervalOK (n : Nat) (row : List Nat) (a b bits : Nat) (negative : Bool) : Bool :=
  let w := row.length
  let first := (w+1)^n
  decide (a ≤ b ∧ 2*b*(w+2)^n ≤ first <<< bits ∧
    Int.ofNat (2*first*b^w) < lowerInterval a b bits negative row)

end OpenMathResearch.LongCycleExcedances.FinitePrefix

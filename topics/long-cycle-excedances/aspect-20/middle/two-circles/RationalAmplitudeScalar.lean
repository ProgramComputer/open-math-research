import RationalAmplitudeArithmetic

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude

/-- The fixed-point amplitude numerator after reifying one height's costs and
one cutoff group's powers. Both inputs are in units of 2⁻⁶⁴. -/
def weightedSum : List Nat → List Nat → Nat
  | cost :: costs, factor :: factors => cost*factor + weightedSum costs factors
  | _, _ => 0

def factorsStep (k previous : Nat) : List Nat → Bool
  | [] => true
  | factor :: factors =>
    decide (scale ≤ factor ∧ previous*(k+3) ≤ k*(factor-scale)) &&
      factorsStep k (factor-scale) factors

/-- Each listed factor bounds one more power of the group's radius multiplier,
plus one. Checking the inequalities does not require choosing a rounding rule. -/
def factorsValid (first : Nat) (factors : List Nat) : Bool :=
  decide (0 < first) && factorsStep first scale factors

/-- The scalar bounds for a single box. The radius and the amplitude cap are
stored in units of 2⁻⁶⁴ and 2⁻¹²⁸, respectively. -/
structure ScalarBox where
  firstHeight : Nat
  lastHeight : Nat
  firstCutoff : Nat
  lastCutoff : Nat
  radius : Nat
  tick : Nat
  amplitudeCap : Nat

def ScalarBox.isolated (box : ScalarBox) : Bool :=
  quotientIsolated box.lastHeight box.firstCutoff

def ScalarBox.prefactorUpper (box : ScalarBox) : Rat :=
  prefactor ((box.radius:Rat)/scale) box.lastCutoff box.isolated

def ScalarBox.penaltyLower (box : ScalarBox) : Rat :=
  penalty box.firstHeight ⟨box.firstCutoff,box.lastCutoff,#[]⟩ (gain box.isolated)

def ScalarBox.logUpper (box : ScalarBox) (numerator : Nat) : Rat :=
  (box.tick:Rat)/8+(numerator:Rat)/(scale^2)-box.penaltyLower

/-- A local scalar check with explicit input vectors. The vectors can be shared
across a whole height or cutoff group. -/
def ScalarBox.accepts (box : ScalarBox) (costs factors : List Nat) : Bool :=
  decide (weightedSum costs factors ≤ box.amplitudeCap) &&
  decide (box.prefactorUpper ≤ expTaylorLower (1/8)^box.tick) &&
  decide (box.logUpper box.amplitudeCap < -5)

end OpenMathResearch.LongCycleExcedances.RationalAmplitude

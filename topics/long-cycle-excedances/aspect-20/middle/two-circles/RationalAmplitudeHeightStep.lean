import RationalAmplitudeArithmetic

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude

deriving instance DecidableEq for UpDyadic

/-- A state at degree j contains the lattice powers at j and the Poisson
terms at j−1. The last Poisson entry is the geometric-tail anchor. -/
structure HeightState where
  lattice : List Nat
  tailPower : Nat
  poisson : List UpDyadic
deriving DecidableEq

structure HeightInputs where
  radius : Nat
  ratios : List Nat
  tailCoefficient : Nat
  tailRatio : Nat
  finalFactor : Nat

def UpDyadic.asRat (term : UpDyadic) : Rat :=
  if 0 ≤ term.exponent then
    ((term.mantissa*2^term.exponent.toNat:Nat):Rat)
  else
    (term.mantissa:Rat)/((2^(-term.exponent).toNat:Nat):Rat)

def radiusArgument (last : Nat) : Rat := (last:Rat)^2/4+piUpper^2

def ratioArgument (last j : Nat) : Rat :=
  let h := (last:Rat)^2/4
  (h+piLower^2)/(h+(2*(j:Rat)+1)^2*piLower^2)

def nominalFrequency (first : Nat) : Nat := ceilDiv (4*maximumDegree+40) first+2

def initializePoisson (radius : Nat) (q : UpDyadic) : Nat → UpDyadic → List UpDyadic
  | 0, _ => []
  | count+1, term =>
    term.mulRatio radius scale :: initializePoisson radius q count (term.mulUp q)

/-- Check the exact starting constants for a traced height. A zero
Poisson length selects the lattice alone. -/
def HeightInputs.initialValid (inputs : HeightInputs) (first last coefficientOne : Nat)
    (q qHalf : UpDyadic) (state : HeightState) : Bool :=
  decide (first ≤ last ∧ inputs.radius = sqrtRoundUp (radiusArgument last)) &&
  decide (inputs.ratios = (List.range 16).map (fun j => sqrtRoundUp (ratioArgument last j))) &&
  decide (inputs.tailCoefficient = roundUp ((1+(last:Rat)^2/(4*piLower^2))/62)) &&
  decide (inputs.tailRatio = inputs.ratios[15]?.getD 0) &&
  decide (state.lattice = inputs.ratios.map (fun q => ceilDiv (q*q) scale)
    ∧ state.tailPower = scale) &&
  decide ((1/expTaylorLower (1/2))^first ≤ q.asRat) &&
  decide (coefficientOne = ceilDiv (inputs.radius*q.toFixed) (scale+q.toFixed)) &&
  (state.poisson.isEmpty ||
    (decide (4 ≤ first ∧ (1/expTaylorLower (1/4))^first ≤ qHalf.asRat ∧ qHalf.toFixed < scale) &&
      decide (inputs.finalFactor = ceilDiv (scale*scale) (scale-qHalf.toFixed)
        ∧ state.poisson = initializePoisson inputs.radius q (nominalFrequency first + 1) q)))

def HeightState.dropPoisson (state : HeightState) : HeightState :=
  {state with poisson := []}

def nextPoisson (radius degree frequency : Nat) : List UpDyadic → List UpDyadic
  | [] => []
  | term :: rest =>
    term.mulRatio (frequency*radius) (degree*scale) ::
      nextPoisson radius degree (frequency+1) rest

def sumPoisson (finalFactor : Nat) : List UpDyadic → Nat
  | [] => 0
  | [term] => ceilDiv (term.toFixed*finalFactor) scale
  | term :: next :: rest => term.toFixed + sumPoisson finalFactor (next::rest)

def HeightInputs.advance (inputs : HeightInputs) (degree : Nat) (state : HeightState) :
    Nat × HeightState :=
  let poisson := nextPoisson inputs.radius degree 1 state.poisson
  let latticeBound :=
    ceilDiv (2*(state.lattice.sum+ceilDiv (inputs.tailCoefficient*state.tailPower) scale)) degree
  let cost := if poisson.isEmpty then latticeBound else min latticeBound (sumPoisson inputs.finalFactor poisson)
  let lattice := List.zipWith (fun power ratio => ceilDiv (power*ratio) scale) state.lattice inputs.ratios
  let tailPower := ceilDiv (state.tailPower*inputs.tailRatio) scale
  (cost,⟨lattice,tailPower,poisson⟩)

/-- Replay a short interval of degree updates. Closed checks can compare the
output coefficients and terminal state with small reified checkpoints. -/
def HeightInputs.advanceBlock (inputs : HeightInputs) (degree : Nat) :
    Nat → HeightState → List Nat × HeightState
  | 0, state => ([],state)
  | count+1, state =>
    let (cost,next) := inputs.advance degree state
    let (costs,last) := inputs.advanceBlock (degree+1) count next
    (cost::costs,last)

/-- A proof object for consecutive verified blocks. The only permitted
change of method drops a Poisson state while leaving the lattice alone. -/
inductive HeightTrace (inputs : HeightInputs) : Nat → HeightState → List Nat → Prop
  | done {degree state} : HeightTrace inputs degree state []
  | next {degree count state next headCosts tail}
      (check : inputs.advanceBlock degree count state = (headCosts,next))
      (rest : HeightTrace inputs (degree+count) next tail) :
      HeightTrace inputs degree state (headCosts ++ tail)
  | drop {degree state costs}
      (rest : HeightTrace inputs degree state.dropPoisson costs) :
      HeightTrace inputs degree state costs

end OpenMathResearch.LongCycleExcedances.RationalAmplitude

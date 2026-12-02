import Init.Data.Rat
import Init.Data.Nat.Log2

set_option autoImplicit false
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude

def scale : Nat := 2^64
def piLower : Rat := 314159/100000
def piUpper : Rat := 314160/100000
def maximumDegree : Nat := 498

def ceilDiv (a b : Nat) : Nat := (a+b-1)/b

def roundUp (q : Rat) : Nat := ceilDiv (q.num.toNat*scale) q.den

def sqrtRoundUp (q : Rat) : Nat :=
  let a := q.num.toNat * scale^2
  let b := q.den
  let r := Nat.sqrt (a/b)
  if r*r*b=a then r else r+1

/-- A dyadic is stored as a natural mantissa times a signed power of two.
Relative rounding keeps tiny input terms available at later degrees. -/
structure UpDyadic where
  mantissa : Nat
  exponent : Int
deriving Repr, Inhabited

def relativeCeiling (a b : Nat) (exponent : Int) : UpDyadic :=
  if a=0 then ⟨0,0⟩ else
    let shift : Int := 64-((a.log2:Int)-b.log2)
    if 0≤shift then ⟨ceilDiv (a*2^shift.toNat) b,exponent-shift⟩
    else ⟨ceilDiv a (b*2^(-shift).toNat),exponent-shift⟩

def relativeRat (q : Rat) : UpDyadic := relativeCeiling q.num.toNat q.den 0

def UpDyadic.mulUp (x y : UpDyadic) : UpDyadic :=
  relativeCeiling (x.mantissa*y.mantissa) 1 (x.exponent+y.exponent)

def UpDyadic.mulRatio (x : UpDyadic) (a b : Nat) : UpDyadic :=
  relativeCeiling (x.mantissa*a) b x.exponent

def UpDyadic.toFixed (x : UpDyadic) : Nat :=
  let shift := x.exponent+64
  if 0≤shift then x.mantissa*2^shift.toNat
  else ceilDiv x.mantissa (2^(-shift).toNat)

/-- Outward multiplication of successive powers. -/
def UpDyadic.powUp (x : UpDyadic) : Nat → UpDyadic
  | 0 => ⟨1,0⟩
  | n+1 => (x.powUp n).mulUp x

def expTaylorLower (x : Rat) : Rat := Id.run do
  let mut value : Rat := 1
  let mut term : Rat := 1
  for j in [1:13] do
    term := term*x/j
    value := value+term
  return value

def halfNegativeUpper : UpDyadic := relativeRat (1/expTaylorLower (1/2))
def quarterNegativeUpper : UpDyadic := relativeRat (1/expTaylorLower (1/4))

structure HeightEnvelope where
  radius : Nat
  costs : Array Nat
deriving Repr

/-- Bounds in units of 2^(-64) at endpoints a/2 and b/2. -/
def heightEnvelope (a b : Nat) : HeightEnvelope := Id.run do
  let v2 : Rat := b^2/4
  let radius := sqrtRoundUp (v2+piUpper^2)
  let rho := (List.range 16).toArray.map fun (j : Nat) =>
    sqrtRoundUp ((v2+piLower^2)/(v2+(2*(j:Rat)+1)^2*piLower^2))
  let mut lattice := rho.map fun w => ceilDiv (w*w) scale
  let tail := roundUp ((1+v2/piLower^2)/62)
  let mut tailPower := scale
  let negative := halfNegativeUpper.powUp a
  let negativeFixed := negative.toFixed
  let mut costs := #[0,ceilDiv (radius*negativeFixed) (scale+negativeFixed)]
  let frequency := if 4≤a then ceilDiv (4*maximumDegree+40) a+2 else 0
  let mut poisson : Array UpDyadic := #[]
  let mut finalFactor := 0
  if frequency>0 then
    let mut exponential := negative
    for _ in [:frequency+1] do
      poisson := poisson.push (exponential.mulRatio radius scale)
      exponential := exponential.mulUp negative
    let halfPower := (quarterNegativeUpper.powUp a).toFixed
    finalFactor := ceilDiv (scale*scale) (scale-halfPower)
  for degree in [2:maximumDegree+1] do
    let latticeBound := ceilDiv (2*(lattice.foldl (·+·) 0+ceilDiv (tail*tailPower) scale)) degree
    let mut coefficient := latticeBound
    if frequency>0 then
      let denominator := degree*scale
      let mut total := 0
      let mut next : Array UpDyadic := #[]
      for j in [:frequency+1] do
        let term := (poisson[j]!.mulRatio ((j+1)*radius) denominator)
        next := next.push term
        if j<frequency then
          total := total+term.toFixed
        else
          total := total+ceilDiv (term.toFixed*finalFactor) scale
      poisson := next
      coefficient := min latticeBound total
    costs := costs.push coefficient
    lattice := (lattice.zip rho).map fun (w,q) => ceilDiv (w*q) scale
    tailPower := ceilDiv (tailPower*rho[15]!) scale
  return ⟨radius,costs⟩

structure CutoffGroup where
  first : Nat
  last : Nat
  factors : Array Nat
deriving Repr

def cutoffGroups : Array CutoffGroup := Id.run do
  let mut first := 8
  let mut groups := #[]
  for _ in [:492] do
    if first≤499 then
      let last := min 499 (first+(first/12-1))
      let mut power := scale
      let mut factors := #[]
      for _ in [1:last] do
        power := ceilDiv (power*(first+3)) first
        factors := factors.push (power+scale)
      groups := groups.push ⟨first,last,factors⟩
      first := last+1
  return groups

def quotientIsolated (lastHeight firstCutoff : Nat) : Bool :=
  decide (1+8*piLower^2/((lastHeight:Rat)^2/4+piLower^2) >
    (1+4/(firstCutoff:Rat))^2)

def prefactor (radius : Rat) (last : Nat) (isolated : Bool) : Rat :=
  if isolated then
    max (4*radius^2/piLower) (2*last*radius/piLower)
  else
    max (max (4*radius^2/piLower) (200/3*last*radius/piLower))
      (2*radius^3/piLower^3)

def prefactorThresholds : Array Nat := Id.run do
  let step := expTaylorLower (1/8)
  let mut value := scale
  let mut thresholds := #[scale]
  for _ in [:299] do
    value := ((value:Rat)*step).floor.toNat
    thresholds := thresholds.push value
  return thresholds

def prefactorTick (upper : Nat) : Nat :=
  ((prefactorThresholds.toList.zipIdx).find? fun (q,_) => upper≤q).getD (0,300) |>.2

def gain (isolated : Bool) : Rat := if isolated then 3 else 14/5

def penaltyAt (sizeFloor aspect a : Nat) (group : CutoffGroup) (g : Rat) : Rat :=
  let nMin := max (sizeFloor:Rat) (1+(a:Rat)^2/(4*piUpper^2))
  max (nMin*g/(group.last+g/2)) ((aspect:Rat)*group.first*g/(group.first+g/2))

def penalty (a : Nat) (group : CutoffGroup) (g : Rat) : Rat :=
  penaltyAt 1000 20 a group g

def amplitude (envelope : HeightEnvelope) (group : CutoffGroup) : Rat :=
  let terms := group.factors.zipIdx
  let sum := terms.foldl (fun acc (factor,j) => acc+factor*envelope.costs[j+1]!) 0
  (sum:Rat)/(scale^2)

def bound (a b : Nat) (envelope : HeightEnvelope) (group : CutoffGroup) : Rat :=
  let isolated := quotientIsolated b group.first
  let tick := prefactorTick (roundUp (prefactor ((envelope.radius:Rat)/scale) group.last isolated))
  (tick:Rat)/8 + amplitude envelope group - penalty a group (gain isolated)

def checkBox (a b : Nat) (envelope : HeightEnvelope) (group : CutoffGroup) : Bool :=
  let isolated := quotientIsolated b group.first
  let pref := prefactor ((envelope.radius:Rat)/scale) group.last isolated
  let tick := prefactorTick (roundUp pref)
  (tick<300) && decide (pref ≤ expTaylorLower (1/8)^tick) &&
    decide ((tick:Rat)/8+amplitude envelope group-penalty a group (gain isolated) < -5)

def checkHeight (a b : Nat) : Bool :=
  let envelope := heightEnvelope a b
  cutoffGroups.all (checkBox a b envelope)

def heightEndpoints : Array Nat := #[
  0, 4, 9, 19, 39, 58, 78, 97, 117, 127, 137, 147, 157, 166, 176,
  181, 186, 191, 196, 201, 206, 211, 216, 221, 226, 231, 236, 240,
  245, 250, 255, 260, 265, 267, 270, 272, 275, 277, 280, 282, 285,
  287, 290, 292, 295, 300, 305, 310, 315, 319, 324, 329, 334, 339,
  344, 349, 354, 358, 363, 368, 373, 378, 383, 388, 393, 397, 402,
  407, 412, 417, 422, 427, 432, 437, 442, 447, 452, 457, 462, 467,
  472, 476, 481, 486, 491, 496, 501, 506, 511, 516, 521, 526, 531,
  536, 541, 546, 551, 560, 570, 580, 590, 600, 610, 620, 630]

def heightPairs : Array (Nat × Nat) :=
  (Array.range (heightEndpoints.size-1)).map fun i =>
    (heightEndpoints[i]!,heightEndpoints[i+1]!)

def allBoxes : Bool := heightPairs.all fun (a,b) => checkHeight a b

#eval (heightPairs.size,cutoffGroups.size)
#eval allBoxes

end OpenMathResearch.LongCycleExcedances.RationalAmplitude

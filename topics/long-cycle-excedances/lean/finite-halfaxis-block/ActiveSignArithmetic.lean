import Init

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.FiniteSigns

def coefficient (row : List Nat) (i : Nat) : Nat := (row[i]?).getD 0

def logConcavityOK : List Nat → Bool
  | a :: b :: c :: rest => decide (a*c ≤ b*b) && logConcavityOK (b :: c :: rest)
  | _ => true

def rowShapeOK (row : List Nat) : Bool :=
  row.all (fun c => decide (0 < c)) && logConcavityOK row

def odd (i : Nat) : Bool := decide (i % 2 = 1)

/-- Directed fixed-point Horner at the negative point `-numerator / 2^bits`. -/
def rounded (numerator bits : Nat) : Bool → List Nat → Int
  | _, [] => 0
  | upper, c :: rest =>
    let product := -(Int.ofNat numerator)*rounded numerator bits (!upper) rest
    (Int.ofNat c <<< 256) + (if upper then -((-product) >>> bits) else product >>> bits)

def signedRounded (negative : Bool) (row : List Nat) (numerator bits : Nat) : Int :=
  if negative then -rounded numerator bits true row else rounded numerator bits false row

def leftShoulderOK (row : List Nat) (numerator bits first : Nat) : Bool :=
  decide (first < 2 ∨ (coefficient row (first-2) <<< bits) ≤ coefficient row (first-1)*numerator)

def rightShoulderOK (row : List Nat) (numerator bits stop : Nat) : Bool :=
  decide (row.length ≤ stop+1 ∨ coefficient row (stop+1)*numerator ≤ (coefficient row stop <<< bits))

/-- Keep an active block whose omitted ends have favorable parity. Then a
strict signed Horner bound on the block suffices, with no tail arithmetic. -/
def activeSignOK (negative : Bool) (row : List Nat) (numerator bits first stop : Nat) : Bool :=
  decide (0 < numerator ∧ first < stop ∧ stop ≤ row.length) &&
    leftShoulderOK row numerator bits first && rightShoulderOK row numerator bits stop &&
    decide (first = 0 ∨ Bool.xor negative (odd (first-1)) = false) &&
    decide (row.length ≤ stop ∨ Bool.xor negative (odd stop) = false) &&
    decide (0 < signedRounded (Bool.xor negative (odd first))
      ((row.drop first).take (stop-first)) numerator bits)

/-- One point carries separate proposed slices for its old and successor rows. -/
structure ActiveEndpoint where
  numerator : Nat
  bits : Nat
  oldFirst : Nat
  oldStop : Nat
  successorFirst : Nat
  successorStop : Nat

structure ActiveWindow where
  lower : ActiveEndpoint
  upper : ActiveEndpoint

def binaryLt (p pe q qe : Nat) : Bool := decide ((p <<< qe) < (q <<< pe))

def activeWindowOK (rank : Nat) (p q : List Nat) (window : ActiveWindow) : Bool :=
  let a := window.lower
  let b := window.upper
  binaryLt 0 0 a.numerator a.bits &&
    binaryLt a.numerator a.bits b.numerator b.bits &&
    binaryLt b.numerator b.bits 1 0 &&
    activeSignOK (odd rank) p a.numerator a.bits a.oldFirst a.oldStop &&
    activeSignOK (!odd rank) p b.numerator b.bits b.oldFirst b.oldStop &&
    activeSignOK (odd (rank+1)) q a.numerator a.bits a.successorFirst a.successorStop &&
    activeSignOK (odd (rank+1)) q b.numerator b.bits b.successorFirst b.successorStop

def activeWindowBlockOK (firstRank : Nat) (p q : List Nat) (windows : List ActiveWindow) : Bool :=
  (windows.zipIdx firstRank).all fun wi => activeWindowOK wi.2 p q wi.1

def activeAdjacentOK (windows : List ActiveWindow) : Bool :=
  (windows.zip (windows.drop 1)).all fun ab =>
    let a := ab.1.upper
    let b := ab.2.lower
    binaryLt a.numerator a.bits b.numerator b.bits

end OpenMathResearch.LongCycleExcedances.FiniteSigns

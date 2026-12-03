import FinitePrefixIntervalArithmetic
import ActiveSignArithmetic

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.FinitePrefix
open FiniteSigns

structure Window where
  lower : Nat
  upper : Nat
  bits : Nat

def frontCount (n : Nat) : Nat := if n ≤ 204 then 4 else 5

def windowOK (n : Nat) (p q : List Nat) (seamBits : Nat) (rank : Nat) (w : Window) : Bool :=
  let negative := odd rank
  decide (0 < w.lower ∧ w.lower < w.upper ∧ (w.upper <<< seamBits) < (1 <<< w.bits)) &&
  intervalOK n p w.lower w.lower w.bits negative &&
  intervalOK n p w.upper w.upper w.bits (!negative) &&
  intervalOK (n+1) q w.lower w.upper w.bits (odd (rank+1))

def windowsOK (n seamBits : Nat) (p q : List Nat) (windows : List Window) : Bool :=
  decide (windows.length = frontCount n ∧ 100*n ≤ 69*seamBits*(frontCount n + 1)) &&
  decide (windows.Pairwise (fun a b => (a.upper <<< b.bits) < (b.lower <<< a.bits))) &&
  (windows.zipIdx 0).all (fun wr => windowOK n p q seamBits wr.2 wr.1)

end OpenMathResearch.LongCycleExcedances.FinitePrefix

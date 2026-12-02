import EndpointArithmetic
import Mathlib.Data.Nat.Sqrt

namespace OpenMathResearch.FiniteIncrement

def rankCenter (n : Nat) := (49*n).sqrt / 20

def Covers (n p : Nat) : Prop :=
  ∃ b : Block, checksBlock b = true ∧ b.first ≤ n ∧ n ≤ b.last ∧
    b.rank = p ∧ b.center = rankCenter n ∧ b.rank ≤ b.first ∧ b.center+1 ≤ b.first

theorem covered_interval (b : Block) {n p : Nat} (h : checksBlock b = true)
    (ends : rankCenter b.first = b.center ∧ rankCenter b.last = b.center)
    (scales : b.rank ≤ b.first ∧ b.center+1 ≤ b.first) (rank : b.rank = p) (left : b.first ≤ n) (right : n ≤ b.last) : Covers n p := by
  have mono {x y : Nat} (xy : x ≤ y) : rankCenter x ≤ rankCenter y :=
    Nat.div_le_div_right (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 49 xy))
  exact ⟨b,h,left,right,rank,le_antisymm (ends.1 ▸ mono left) (ends.2 ▸ mono right),scales⟩

end OpenMathResearch.FiniteIncrement

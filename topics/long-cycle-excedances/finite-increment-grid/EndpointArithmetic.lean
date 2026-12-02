import Mathlib.Data.Nat.Choose.Basic

namespace OpenMathResearch.FiniteIncrement

structure Block where
  first : Nat
  last : Nat
  rank : Nat
  center : Nat
  peak : Nat

/-- Clear the common denominator in the binomial grid. -/
def gridNumerator (n p d : Nat) : Nat :=
  (n.descFactorial d / d.factorial) * (List.range (p-1)).foldl
    (fun total j => total + (j+1)^d * (p-(j+1))^(n-d)) 0

def checksBudget (b : Block) (q cap : Nat) : Bool := Id.run do
  let n := b.first
  let p := b.rank
  let correction := 2*n*q*(q-1)^n
  let base := p^n * (q^n - correction)
  let upper := (b.peak + 2*n*p*(p-1)^n)*q^(n+1)
  let loss := 2*(n+1)*(p-1)^(n+1)*q^(n+1)
  return decide (correction < q^n ∧ 100*upper < cap*base ∧ 1000*loss < base)

def checksBlock (b : Block) : Bool :=
  (List.range (b.first+1)).all (fun d => decide (gridNumerator b.first b.rank d ≤ b.peak)) &&
  checksBudget b (b.center+1) 67 && (decide (b.center < b.rank) || checksBudget b b.center 57)

theorem checked_peak (b : Block) (h : checksBlock b = true) {d : Nat} (hd : d ≤ b.first) :
    gridNumerator b.first b.rank d ≤ b.peak := by
  have pieces := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  have atd := (List.all_eq_true.mp pieces.1) d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true atd

theorem checked_near (b : Block) (h : checksBlock b = true) : checksBudget b (b.center+1) 67 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

theorem checked_center (b : Block) (h : checksBlock b = true) (hp : b.rank ≤ b.center) :
    checksBudget b b.center 57 = true := by
  have centre := (Bool.and_eq_true_iff.mp h).2
  simpa [Nat.not_lt.mpr hp] using centre

end OpenMathResearch.FiniteIncrement

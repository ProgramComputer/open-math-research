import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace OpenMathResearch.FiniteSuppression
open Finset

/-- Probability that all cycles of a uniform permutation reach a length cutoff. -/
def roughQ (b p : ℕ) : ℚ :=
  if p = 0 then 1 else if b = 0 then 1 else if p < b then 0 else
    (((List.range (p-b+1)).attach.map fun r => roughQ b r.val).sum)/(p:ℚ)
termination_by p
decreasing_by
  have hr := List.mem_range.mp r.property
  omega

/-- The integral numerator for the probability of a binomial count below k. -/
def missNumerator (n p j k : ℕ) : ℕ :=
  ((List.range k).map fun i => (n.descFactorial i / i.factorial)*j^i*(p-j)^(n-i)).sum

def missQ (n p j k : ℕ) : ℚ := (missNumerator n p j k:ℚ)/(p:ℚ)^n

def lowerQ (n p k choice : ℕ) : ℚ :=
  if choice = 0 then 1/(p:ℚ) else
    roughQ choice p - ((List.range (p+1-choice)).map fun j =>
      missQ n p (j+choice) k/(j+choice:ℕ)).sum

def upperQ (n p k choice : ℕ) : ℚ :=
  if choice = 0 then 1 - missQ (n-1) p 1 (k-1)/p else
    roughQ choice p + ((List.range (choice-1)).map fun j =>
      (1-missQ n p (j+1) k)/(j+1:ℕ)).sum

def errorQ (n p : ℕ) : ℚ := 2*(n:ℚ)*(1-1/(p:ℚ))^n

def expLowerQ (n q : ℕ) : ℚ :=
  ((List.range 21).map fun j => ((n:ℚ)/(q:ℚ)^2)^j/j.factorial).sum

structure Box where
  rank : ℕ
  nLo : ℕ
  nHi : ℕ
  kLo : ℕ
  kHi : ℕ
  leftLower : ℕ
  rightLower : ℕ
  leftUpper : ℕ
  rightUpper : ℕ

def boxes : List Box := [
  ⟨6,294,298,38,42,1,1,0,0⟩,
  ⟨6,294,298,43,47,1,2,0,2⟩,
  ⟨6,294,312,28,37,1,1,0,0⟩,
  ⟨6,294,312,48,67,2,2,0,2⟩,
  ⟨6,294,331,8,27,1,1,0,0⟩,
  ⟨6,294,331,68,86,2,3,2,2⟩,
  ⟨6,294,331,87,165,0,0,2,2⟩,
  ⟨6,299,303,38,47,1,2,0,0⟩,
  ⟨6,304,312,38,47,1,2,0,0⟩,
  ⟨6,313,331,28,47,1,1,0,0⟩,
  ⟨6,313,331,48,67,2,2,0,2⟩,
  ⟨7,400,432,8,60,2,2,0,0⟩,
  ⟨7,400,432,61,86,2,2,2,2⟩,
  ⟨7,400,432,87,112,3,3,2,2⟩,
  ⟨7,400,432,113,216,0,0,2,2⟩,
  ⟨8,523,545,8,74,2,2,0,0⟩,
  ⟨8,523,545,75,140,3,3,2,2⟩,
  ⟨8,523,545,141,272,0,0,2,3⟩,
  ⟨9,662,672,8,172,3,3,0,0⟩,
  ⟨9,662,672,173,336,0,0,3,3⟩
]

def Box.Covers (b : Box) (h n k : ℕ) : Prop :=
  b.rank = h ∧ b.nLo ≤ n ∧ n ≤ b.nHi ∧ b.kLo ≤ k ∧ k ≤ b.kHi

def Box.leftFloor (b : Box) : ℚ :=
  lowerQ b.nLo b.rank b.kHi b.leftLower - errorQ b.nLo b.rank

def Box.rightFloor (b : Box) : ℚ :=
  lowerQ b.nLo (b.rank+1) b.kHi b.rightLower - errorQ b.nLo (b.rank+1)

def Box.leftCeiling (b : Box) : ℚ := upperQ b.nHi b.rank b.kLo b.leftUpper

def Box.rightCeiling (b : Box) : ℚ := upperQ b.nHi (b.rank+1) b.kLo b.rightUpper

def Box.Budget (b : Box) : Prop :=
  0 < b.leftFloor ∧ 0 < b.rightFloor ∧
  150*b.leftCeiling < expLowerQ b.nLo (b.rank+1)*b.rightFloor ∧
  150*b.rightCeiling < expLowerQ b.nLo (b.rank+1)*b.leftFloor

instance boxBudgetDecidable (b : Box) : Decidable b.Budget := by unfold Box.Budget; infer_instance

/-- Above the indicated endpoint the factor-five ratio bound suffices. -/
def fallbackStart (h : ℕ) : ℕ :=
  if h=6 then 332 else if h=7 then 433 else if h=8 then 546 else if h=9 then 673 else
  if h=10 then 817 else if h=11 then 988 else 251

theorem fallback_exp_lower {h : ℕ} (hh : 0 < h) (hH : h ≤ 11) :
    750*((h:ℚ)+1)/h < expLowerQ (fallbackStart h) (h+1) := by
  interval_cases h <;> decide +kernel

theorem suppression_box_cover {h n k : ℕ} (hh : 0 < h) (hH : h ≤ 11)
    (hn : 251 ≤ n) (hk : 8 ≤ k) (hkn : 2*k ≤ n) (hs : 400*h^2 ≤ 49*n) :
    fallbackStart h ≤ n ∨ ∃ b ∈ boxes, b.Covers h n k := by
  interval_cases h <;> simp [fallbackStart,boxes,Box.Covers] <;>
    norm_num at hs ⊢ <;> omega

theorem box_domains (b : Box) (hb : b ∈ boxes) :
    0 < b.rank ∧ b.rank+1 ≤ b.nLo ∧ b.kHi ≤ b.nLo ∧
    2 ≤ b.kLo ∧ b.kLo ≤ b.nHi ∧
    b.leftLower ≤ b.rank ∧ b.rightLower ≤ b.rank+1 ∧
    b.leftUpper ≤ b.rank ∧ b.rightUpper ≤ b.rank+1 := by
  have h : (boxes.all (fun r => decide (0 < r.rank ∧ r.rank+1 ≤ r.nLo ∧ r.kHi ≤ r.nLo ∧
    2 ≤ r.kLo ∧ r.kLo ≤ r.nHi ∧ r.leftLower ≤ r.rank ∧ r.rightLower ≤ r.rank+1 ∧
    r.leftUpper ≤ r.rank ∧ r.rightUpper ≤ r.rank+1))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem box_budgets (b : Box) (hb : b ∈ boxes) : b.Budget := by
  have h : boxes.all (fun r => decide r.Budget) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

#print axioms fallback_exp_lower
#print axioms suppression_box_cover
#print axioms box_budgets
end OpenMathResearch.FiniteSuppression

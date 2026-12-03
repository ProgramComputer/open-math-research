import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 0
namespace RepositoryQuotientAudit

def shortLowPair (n k : ℕ) : Prop :=
  match k with
  | 8 => (16 ≤ n ∧ n ≤ 31)
  | 9 => (18 ≤ n ∧ n ≤ 26) ∨ (30 ≤ n ∧ n ≤ 31)
  | 10 => n = 20 ∨ (23 ≤ n ∧ n ≤ 27) ∨ (31 ≤ n ∧ n ≤ 34)
  | 11 => (26 ≤ n ∧ n ≤ 27) ∨ n = 34
  | _ => False

def occupiedSmallCutoffPair (n k : ℕ) : Prop :=
  match k with
  | 9 => (27 ≤ n ∧ n ≤ 29) ∨ (32 ≤ n ∧ n ≤ 35) ∨ (38 ≤ n ∧ n ≤ 250)
  | 10 => (21 ≤ n ∧ n ≤ 22) ∨ (28 ≤ n ∧ n ≤ 30) ∨ (35 ≤ n ∧ n ≤ 250)
  | 11 => (22 ≤ n ∧ n ≤ 25) ∨ (28 ≤ n ∧ n ≤ 33) ∨ (35 ≤ n ∧ n ≤ 250)
  | 12 => (24 ≤ n ∧ n ≤ 250)
  | _ => False

theorem original_finite_scope_cover {n k : ℕ} (hk : 8 ≤ k) (hn : 2*k ≤ n) (hN : n ≤ 250) :
    (k=8 ∧ 32 ≤ n) ∨ (k=9 ∧ (n=36 ∨ n=37)) ∨ shortLowPair n k ∨
    (144 ≤ n ∧ n+1<3*k) ∨ (13 ≤ k ∧ 3*k ≤ n+1 ∧ n ≤ 20*k) ∨
    (13 ≤ k ∧ 2*k<n ∧ n≤143 ∧ n+1<3*k) ∨
    (13 ≤ k ∧ k≤71 ∧ n=2*k) ∨ occupiedSmallCutoffPair n k := by
  by_cases small : k≤12
  · interval_cases k <;> simp [shortLowPair, occupiedSmallCutoffPair] <;> omega
  · by_cases twoCycle : n+1 < 3*k
    · omega
    · have bound : 20*13 > 250 := by decide
      omega

#print axioms original_finite_scope_cover
end RepositoryQuotientAudit

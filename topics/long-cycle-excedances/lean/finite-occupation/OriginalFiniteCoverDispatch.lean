import OriginalFiniteScopeCover

set_option autoImplicit false
namespace RepositoryQuotientAudit

/-- Read the verified finite cutoffs at their own precise boundaries. -/
theorem original_finite_scope_dispatch (P : ℕ → ℕ → Prop)
    (cutoffEight : ∀ n, 32 ≤ n → n ≤ 250 → P n 8)
    (cutoffNine36 : P 36 9) (cutoffNine37 : P 37 9)
    (short : ∀ n k, 8 ≤ k → k ≤ 11 → shortLowPair n k → P n k)
    (lowerTwoCycle : ∀ n k, 144 ≤ n → n ≤ 191 → 2*k ≤ n → n+1 < 3*k → P n k)
    (upperTwoCycle : ∀ n k, 192 ≤ n → n ≤ 250 → 2*k ≤ n → n+1 < 3*k → P n k)
    (aboveBoundary : ∀ n k, 13 ≤ k → 3*k ≤ n+1 → n ≤ 250 → n ≤ 20*k → P n k)
    (belowBoundary : ∀ n k, 13 ≤ k → 2*k < n → n ≤ 143 → n+1 < 3*k → P n k)
    (doubleBoundary : ∀ k, 13 ≤ k → k ≤ 71 → P (2*k) k)
    (tiny : ∀ n k, 9 ≤ k → k ≤ 12 → occupiedSmallCutoffPair n k → P n k)
    {n k : ℕ} (hk : 8 ≤ k) (hn : 2*k ≤ n) (hN : n ≤ 250) : P n k := by
  rcases original_finite_scope_cover hk hn hN with
    ⟨rfl,h32⟩ | ⟨rfl,rfl|rfl⟩ | hs | ⟨h144,hlo⟩ | ⟨h13,hmin,hmax⟩ |
      ⟨h13,hlt,h143,hthird⟩ | ⟨h13,h71,rfl⟩ | hsmall
  · exact cutoffEight n h32 hN
  · exact cutoffNine36
  · exact cutoffNine37
  · apply short n k hk _ hs
    unfold shortLowPair at hs
    split at hs <;> simp_all
  · by_cases low : n ≤ 191
    · exact lowerTwoCycle n k h144 low hn hlo
    · exact upperTwoCycle n k (by omega) hN hn hlo
  · exact aboveBoundary n k h13 hmin hN hmax
  · exact belowBoundary n k h13 hlt h143 hthird
  · exact doubleBoundary k h13 h71
  · have bounds : 9 ≤ k ∧ k ≤ 12 := by
      unfold occupiedSmallCutoffPair at hsmall
      split at hsmall <;> simp_all
    exact tiny n k bounds.1 bounds.2 hsmall

#print axioms original_finite_scope_dispatch
end RepositoryQuotientAudit

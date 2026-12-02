import WitnessLedger

set_option autoImplicit false

namespace WitnessLedger

/-- Order an integer phase-rank interval by increasing rank. The upper endpoint
is the first rank that the analytic argument must supply. -/
def rankIntervalKeys (k n low upper : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (upper-low)).map fun i => (k,n,low+i)

def rankIntervalCheck (k n low upper : ℕ) (gaps : List Gap) : Bool :=
  decide (gaps.map Gap.key = rankIntervalKeys k n low upper)

theorem gap_of_rankIntervalCheck {k n low upper rank : ℕ} {gaps : List Gap}
    (checked : rankIntervalCheck k n low upper gaps = true)
    (first : low ≤ rank) (last : rank < upper) :
    ∃ g ∈ gaps, g.k = k ∧ g.n = n ∧ g.rank = rank := by
  have hkeys := of_decide_eq_true checked
  have hmem : (k,n,rank) ∈ gaps.map Gap.key := by
    rw [hkeys]
    apply List.mem_map.mpr
    exact ⟨rank-low, List.mem_range.mpr (by omega), by
      rw [show low+(rank-low) = rank by omega]⟩
  obtain ⟨g,hg,hkey⟩ := List.mem_map.mp hmem
  exact ⟨g,hg,by simpa [Gap.key] using hkey⟩

#print axioms gap_of_rankIntervalCheck
end WitnessLedger

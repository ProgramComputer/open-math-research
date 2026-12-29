import BatchClaim

namespace Batching

/-- A feasible comparison suffices. Existence of an optimum follows
by choosing the smallest natural cost with a feasible plan. -/
theorem viaComparison (k n : ℕ) (d : Instance) (c : Plan)
    (hn : d.n = n) (hs : d.small k = true) (hg : d.feasible d.greedy = true)
    (hc : d.feasible c = true)
    (hlt : (k + 4) * d.cost c < (k + 1) * d.cost d.greedy) :
    Violation k n := by
  classical
  have hex : ∃ m, ∃ p, d.feasible p = true ∧ d.cost p = m := ⟨_, c, hc, rfl⟩
  obtain ⟨p, hp, e⟩ := Nat.find_spec hex
  have best (q) (hq : d.feasible q = true) : d.cost p ≤ d.cost q :=
    by rw [e]; exact Nat.find_min' hex ⟨q, hq, rfl⟩
  exact ⟨d, hn, hs, hg, p, ⟨hp, best⟩, lt_of_le_of_lt (Nat.mul_le_mul_left _ (best c hc)) hlt⟩

def jobs (k : ℕ) (scales : List ℕ) : Instance where
  n := scales.length * (k + 1)
  families := scales.length
  cap := 1000 * k + 1
  family i := i / (k + 1)
  volume i := if i % (k + 1) = k - 1 then 2 else 1000
  weight i := (scales[i / (k + 1)]? |>.getD 0) *
    (if i % (k + 1) = k - 1 then 2 else if i % (k + 1) = k then 999 else 1001)

def together (d : Instance) : Plan :=
  d.sequence ((List.range d.families).flatMap fun f =>
    [(d.members f).filter fun j => d.volume j == 1000,
     (d.members f).filter fun j => d.volume j == 2])

def three := jobs 3 [16, 8, 8, 4, 4, 4, 2, 2, 2, 1]
def seven := jobs 7 [6, 6, 1, 1, 1, 1]

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem first : Violation 3 40 := by
  apply viaComparison 3 40 three (together three)
  all_goals decide +kernel

theorem second : Violation 7 48 := by
  apply viaComparison 7 48 seven (together seven)
  all_goals decide +kernel

theorem resolution : Claim := ⟨first, second⟩

end Batching

#print axioms Batching.resolution

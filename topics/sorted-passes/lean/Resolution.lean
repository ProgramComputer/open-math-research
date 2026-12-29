import DecreasingClaim

namespace Decreasing

def exampleList : Instance := ⟨12, 12, 9, fun i => if i < 2 then 6 else 1⟩

/-- Pair both large identities five times, then omit each unit once
in the seven bins assigned to each of the two large identities. -/
def omitGroup (i : ℕ) : List Bin :=
  (List.range 7).map fun j => i :: ((List.range 7).erase j).map (· + 2)

def comparison : List Bin := List.replicate 5 [0, 1] ++ omitGroup 0 ++ omitGroup 1

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

theorem sorted_input : exampleList.admissible := by
  unfold Instance.admissible
  decide +kernel

theorem offline : exampleList.legal comparison := by
  unfold Instance.legal
  decide +kernel

theorem count : exampleList.allocate.length = 24 := by
  decide +kernel

theorem resolution : Claim := by
  refine ⟨exampleList, comparison, sorted_input, offline, ?_⟩
  rw [count, show comparison.length = 19 by decide +kernel]
  decide

#print axioms resolution
end Decreasing

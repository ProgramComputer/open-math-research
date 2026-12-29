import RepeatClaim

namespace Repeated

def jobs : List ℕ := List.replicate 6 12 ++ List.replicate 6 28 ++
  List.replicate 6 41 ++ List.replicate 6 42 ++ List.replicate 6 43

def oneRound : Bins := (List.range 6).map (fun i => [i, i+6, i+24]) ++
  (List.range 6).map (fun i => [i+12, i+18])

def comparison : Bins := oneRound ++ oneRound

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem legal : valid 83 jobs := by
  unfold valid
  decide +kernel

theorem offline : feasible 83 2 jobs comparison := by
  unfold feasible
  decide +kernel

theorem online : (firstFit 83 2 jobs).length = 34 := by
  decide +kernel

theorem resolution : Claim := by
  intro upper
  have h := upper 83 2 jobs (by decide) legal comparison offline
  have hc : comparison.length = 24 := by decide +kernel
  rw [online, hc] at h
  exact (by decide : ¬ 8 * 34 ≤ 11 * 24) h

#print axioms resolution
end Repeated

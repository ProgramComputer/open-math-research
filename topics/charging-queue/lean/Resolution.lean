import Drift
import Policies

/-! Four finite certificates. Add a constant to the battery credit to keep
the terminal potential nonnegative. -/
noncomputable section
namespace EV

def battery (s : State) : ℝ := 3 - 7 * (s.b : ℝ) / 3

lemma battery_cap : cap full.policy grid (7/8) := by
  have h : Cert full R grid battery (7/8) := by
    refine ⟨Or.inl rfl, full_closed, ?_, ?_⟩
    · intro s hs
      rcases hs with rfl | rfl <;> norm_num [battery, start]
    · intro s hs
      rcases hs with rfl | rfl <;>
        norm_num [full, battery, start, Rule.term, Rule.after, step, grid, min_def]
  apply h.achieves (by norm_num) 5 (by norm_num)
  norm_num [full, battery, start, Rule.term, Rule.after, step, grid, min_def]

def waiting (_s : State) : ℝ := 0

lemma waiting_cap : cap full.policy queue 1 := by
  have h : Cert full R queue waiting 1 := by
    refine ⟨Or.inl rfl, full_closed, ?_, ?_⟩
    · intro s hs
      rcases hs with rfl | rfl <;> norm_num [waiting, start]
    · intro s hs
      rcases hs with rfl | rfl <;>
        norm_num [full, waiting, start, Rule.term, Rule.after, step, queue, min_def]
  apply h.achieves (by norm_num) 5 (by norm_num)
  norm_num [full, waiting, start, Rule.term, Rule.after, step, queue, min_def]

def forcedBill (s : State) : ℝ := 2 * (s.q : ℝ) - 7 * (s.b : ℝ) / 4

lemma forcedBill_cap : cap forced.policy grid (7/8) := by
  have h : Cert forced T grid forcedBill (7/8) := by
    refine ⟨Or.inl (Or.inl rfl), forced_closed, ?_, ?_⟩
    · intro s hs
      rcases hs with (rfl | rfl) | rfl <;> norm_num [forcedBill, start]
    · intro s hs
      rcases hs with (rfl | rfl) | rfl <;>
        norm_num [forced, forcedBill, start, Rule.term, Rule.after, step, grid, min_def, serve]
  apply h.achieves (by norm_num) 5 (by norm_num)
  norm_num [forced, forcedBill, start, Rule.term, Rule.after, step, grid, min_def, serve]

def forcedWait (s : State) : ℝ := (s.q : ℝ) - (s.b : ℝ) / 4

lemma forcedWait_cap : cap forced.policy queue (9/8) := by
  have h : Cert forced T queue forcedWait (9/8) := by
    refine ⟨Or.inl (Or.inl rfl), forced_closed, ?_, ?_⟩
    · intro s hs
      rcases hs with (rfl | rfl) | rfl <;> norm_num [forcedWait, start]
    · intro s hs
      rcases hs with (rfl | rfl) | rfl <;>
        norm_num [forced, forcedWait, start, Rule.term, Rule.after, step, queue, min_def, serve]
  apply h.achieves (by norm_num) 5 (by norm_num)
  norm_num [forced, forcedWait, start, Rule.term, Rule.after, step, queue, min_def, serve]

theorem resolution : Claim := by
  refine ⟨⟨⟨full.policy, battery_cap, waiting_cap⟩, ?_⟩,
    ⟨⟨forced.policy, forcedBill_cap, forcedWait_cap⟩, ?_⟩, by norm_num⟩
  · intro P _ e he
    exact no_smaller he (queue_bound P)
  · intro P hb e he
    exact joint_lower hb he (greedy_bound P)

#print axioms EV.resolution
end EV

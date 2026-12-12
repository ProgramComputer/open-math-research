import MarkedTraceColor
import MarkedRun

namespace LadderMark

theorem observeNew_marked (b : Boundary) (m : Mask) (c : Choice) (g : List LocalEdge) (i : Bool) :
    (observeNew b m c g).marked i = m.has i := by
  rcases m with ⟨a,b'⟩
  cases a <;> cases b' <;> cases i <;> simp only [observeNew]
  all_goals repeat first | rfl | split

theorem step_marked {b d : Boundary} {m : Mask} {c : Choice} {w : Weight}
    (h : step b m c = some (d,w)) (i : Bool) : d.marked i = m.has i := by
  unfold step at h
  dsimp only at h
  split at h
  · cases Option.some.inj h
    exact observeNew_marked _ _ _ _ _
  · contradiction

theorem Trace.run_marked {n : ℕ} {tr : Trace n} {s : Snapshot}
    (h : tr.run = some s) (i : Bool) : s.front.marked i = tr.mask.has i := by
  cases tr with
  | initial m r =>
    cases hStep : step .empty m (false,false,r) with
    | none => simp [Trace.run,hStep] at h
    | some dw =>
      simp only [Trace.run,hStep,Option.map_some,Option.some.injEq] at h
      rw [← h]
      exact step_marked hStep i
  | extend prev m c =>
    cases hPrev : prev.run with
    | none => simp [Trace.run,hPrev] at h
    | some old =>
      cases hPhase : old.phase.next m with
      | none => simp [Trace.run,hPrev,hPhase] at h
      | some p =>
        cases hStep : step old.front m c with
        | none => simp [Trace.run,hPrev,hPhase,hStep] at h
        | some dw =>
          simp only [Trace.run,hPrev,hPhase,hStep,Option.bind_some,
            Option.map_some,Option.some.injEq] at h
          rw [← h]
          exact step_marked hStep i

/-- Successful traces choose only monochromatic edges. This local feature
also ensures vertex disjointness of their two literal edge subsets. -/
theorem Trace.run_monochromatic {n : ℕ} {tr : Trace n} {s : Snapshot}
    (h : tr.run = some s) : tr.monochromatic := by
  induction tr generalizing s with
  | initial m r =>
    cases hStep : step .empty m (false,false,r) with
    | none => simp [Trace.run,hStep] at h
    | some dw =>
      have hMono := ((step_success_iff .empty m (false,false,r)).mp (by simp [hStep])).1
      exact ((mono_iff_color_match _ _ _).mp hMono).2.2
  | extend prev m c ih =>
    cases hPrev : prev.run with
    | none => simp [Trace.run,hPrev] at h
    | some old =>
      cases hPhase : old.phase.next m with
      | none => simp [Trace.run,hPrev,hPhase] at h
      | some p =>
        cases hStep : step old.front m c with
        | none => simp [Trace.run,hPrev,hPhase,hStep] at h
        | some dw =>
          have hMono := ((step_success_iff old.front m c).mp (by simp [hStep])).1
          have hm := (mono_iff_color_match _ _ _).mp hMono
          rw [prev.run_marked hPrev false,prev.run_marked hPrev true] at hm
          exact ⟨ih hPrev,hm⟩

theorem Trace.run_disjoint {n : ℕ} {tr : Trace n} {s : Snapshot} (h : tr.run = some s) :
    ¬ Six.meets (tr.piece true) (tr.piece false) :=
  tr.disjoint_colors (run_monochromatic h)

#print axioms Trace.run_disjoint

end LadderMark

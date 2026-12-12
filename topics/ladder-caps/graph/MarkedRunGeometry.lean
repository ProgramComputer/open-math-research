import MarkedRunColor
import MarkedRed

namespace LadderMark

open Six

theorem Trace.white_avoids_mark {n : ℕ} {tr : Trace n} (h : tr.monochromatic)
    (i : Bool) (hi : tr.mask.has i = true) : ¬ usesSite (tr.piece false) (n,i) := by
  intro hv
  have hh := tr.usesSite_has_color h false (n,i) hv
  rw [tr.color_front i,hi] at hh
  contradiction

theorem Trace.red_has_mark {n : ℕ} {tr : Trace n} (h : tr.monochromatic)
    (i : Bool) (hi : usesSite (tr.piece true) (n,i)) : tr.mask.has i = true :=
  (tr.color_front i).symm.trans (tr.usesSite_has_color h true (n,i) hi)

/-- A successful oriented run agrees with the two literal colored
graphs obtained by placing the selected edges. -/
theorem Trace.run_geometry {n : ℕ} {tr : Trace n} {s : Snapshot} (h : tr.run = some s) :
    s.front = observeColors (tr.piece false) (tr.piece true) tr.mask n ∧
    s.weight =
      ((tr.piece true).card,(rest (tr.piece false) (n,false) (n,true)).card) := by
  induction tr generalizing s with
  | initial m r =>
    cases hStep : step .empty m (false,false,r) with
    | none => simp [Trace.run,hStep] at h
    | some dw =>
      obtain ⟨d,k⟩ := dw
      simp only [Trace.run,hStep,Option.map_some,Option.some.injEq] at h
      rw [← h]
      have hg := firstGraph_observe hStep
      have hk := step_weight_red_edges hStep
      rw [← first_red_card] at hk
      exact ⟨hg.1.symm,Prod.ext hk (hg.2.trans (first_rest_zero m r).symm)⟩
  | @extend n prev m c ih =>
    cases hPrev : prev.run with
    | none => simp [Trace.run,hPrev] at h
    | some old =>
      cases hPhase : old.phase.next m with
      | none => simp [Trace.run,hPrev,hPhase] at h
      | some phase =>
        cases hStep : step old.front m c with
        | none => simp [Trace.run,hPrev,hPhase,hStep] at h
        | some dw =>
          obtain ⟨d,k⟩ := dw
          simp only [Trace.run,hPrev,hPhase,hStep,Option.bind_some,Option.map_some,
            Option.some.injEq] at h
          rw [← h]
          have ho := ih hPrev
          have white := prev.piece_subset_grid false
          have red := prev.piece_subset_grid true
          have hMono := prev.run_monochromatic hPrev
          have hWr := prev.white_avoids_mark hMono
          have hRe := prev.red_has_mark hMono
          have hStep' := ho.1 ▸ hStep
          have H := colored_append_observe white red hWr hRe hStep'
          dsimp only at H
          rw [restrict_eq_restrictMask,restrict_eq_restrictMask] at H
          have hk := step_weight_red_edges hStep'
          rw [restrict_eq_restrictMask] at hk
          have hApp := append_card red (c.restrictMask prev.mask m true)
          rw [← hk] at hApp
          exact ⟨H.1.symm,Prod.ext
            ((congrArg (fun a : Weight => a.1+k.1) ho.2).trans hApp.symm)
            ((congrArg (fun a : Weight => a.2+k.2) ho.2).trans H.2.symm)⟩

#print axioms Trace.run_geometry

end LadderMark

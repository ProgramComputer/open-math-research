import MarkedRunGeometry

namespace LadderMark

open Six

private theorem first_red_rest_zero (m : Mask) (r : Bool) :
    (rest (firstGraph m r true) (0,false) (0,true)).card = 0 := by
  have hEq : firstGraph m r true = firstGraph (!m.1,m.2) r false := by
    rcases m with ⟨a,b⟩
    cases a <;> cases r <;> rfl
  rw [hEq]
  exact first_rest_zero _ _

private theorem outside_red_choice (old : Mask) (c : Choice)
    (h₁ : c.1 = true → old.has false = false)
    (h₂ : c.2.1 = true → old.has true = false) :
    c.restrictMask old (false,false) true = (false,false,false) := by
  rcases old with ⟨a,b⟩
  rcases c with ⟨x,y,z⟩
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;>
    simp [Choice.restrictMask,Mask.has] at *

private theorem exit_ne_separate {b : Boundary} {c : Choice}
    (h : (step b (false,false) c).isSome = true) :
    b ≠ .markedSeparate := by
  intro he
  subst b
  have hp := ((step_success_iff .markedSeparate (false,false) c).mp h).2
  contradiction

/-- Before the marked interval there are no red edges. During the
interval no red edge-containing component can close. Once it ends,
a nonempty red edge set is connected. -/
theorem Trace.run_red_invariant {n : ℕ} {tr : Trace n} {s : Snapshot}
    (h : tr.run = some s) :
    (s.phase = .before → tr.piece true = ∅) ∧
    (s.phase = .during → (rest (tr.piece true) (n,false) (n,true)).card = 0) ∧
    (s.phase = .after → (tr.piece true).Nonempty → Connected (tr.piece true)) := by
  induction tr generalizing s with
  | initial m r =>
    cases hStep : step .empty m (false,false,r) with
    | none => simp [Trace.run,hStep] at h
    | some dw =>
      simp only [Trace.run,hStep,Option.map_some,Option.some.injEq] at h
      rw [← h]
      refine ⟨?_,fun _ => first_red_rest_zero _ _,?_⟩
      · intro hBefore
        by_cases hm : m = (false,false)
        · subst m
          cases r <;> rfl
        · simp [firstPhase,hm] at hBefore
      · intro hAfter
        by_cases hm : m = (false,false) <;> simp [firstPhase,hm] at hAfter
  | @extend n prev m c ih =>
    cases hPrev : prev.run with
    | none => simp [Trace.run,hPrev] at h
    | some old =>
      cases hPhase : old.phase.next m with
      | none => simp [Trace.run,hPrev,hPhase] at h
      | some p =>
        cases hStep : step old.front m c with
        | none => simp [Trace.run,hPrev,hPhase,hStep] at h
        | some dw =>
          have hMono := Trace.run_monochromatic h
          change prev.monochromatic ∧ _ at hMono
          have hOldMono := prev.run_monochromatic hPrev
          simp only [Trace.run,hPrev,hPhase,hStep,Option.bind_some,Option.map_some,
            Option.some.injEq] at h
          rw [← h]
          have hRed := ih hPrev
          have hGeo := (prev.run_geometry hPrev).1
          have hRedMark := prev.red_has_mark hOldMono
          have before_iff : p = .before → old.phase = .before ∧ m = (false,false) := by
            cases ho : old.phase <;> by_cases hm : m = (false,false) <;>
              simp [Phase.next,ho,hm] at hPhase <;> simp [← hPhase,hm]
          have during_iff : p = .during → old.phase ≠ .after ∧ m ≠ (false,false) := by
            cases ho : old.phase <;> by_cases hm : m = (false,false) <;>
              simp [Phase.next,ho,hm] at hPhase <;> simp [← hPhase,hm]
          have after_iff : p = .after → old.phase ≠ .before ∧ m = (false,false) := by
            cases ho : old.phase <;> by_cases hm : m = (false,false) <;>
              simp [Phase.next,ho,hm] at hPhase <;> simp [← hPhase,hm]
          have hNoApp (hm : m = (false,false)) :
              (Trace.extend prev m c).piece true = prev.piece true := by
            subst m
            have hr := outside_red_choice prev.mask c hMono.2.1 hMono.2.2.1
            change (c.restrictMask prev.mask (false,false) true).append n (prev.piece true) = _
            rw [hr]
            rfl
          have hRedKeep (ho : old.phase ≠ .after) :
              (rest (prev.piece true) (n,false) (n,true)).card = 0 := by
            cases href : old.phase
            · rw [hRed.1 href]
              simp [rest,blocks_empty]
            · exact hRed.2.1 href
            · exact (ho href).elim
          refine ⟨?_, ?_, ?_⟩
          · intro hBefore
            have hb := before_iff hBefore
            exact (hNoApp hb.2).trans (hRed.1 hb.1)
          · intro hDuring
            have hi := during_iff hDuring
            have hStep' : (step (observeColors (prev.piece false) (prev.piece true) prev.mask n)
                m c).isSome = true := by rw [← hGeo,hStep]; rfl
            have hk := red_rest_invariant (prev.piece_subset_grid true) hRedMark hi.2 hStep'
            dsimp only at hk
            rw [restrict_eq_restrictMask] at hk
            exact hk.trans (hRedKeep hi.1)
          · intro hAfter
            have ha := after_iff hAfter
            rw [hNoApp ha.2]
            cases href : old.phase
            · exact (ha.1 href).elim
            · have hs : old.front ≠ .markedSeparate := by
                apply exit_ne_separate (c := c)
                rw [← ha.2,hStep]
                rfl
              exact red_connected_of_end hRedMark (hRed.2.1 href) (hGeo ▸ hs)
            · exact hRed.2.2 href

/-- Every successful terminal run of positive marked degree represents a
connected nonempty red piece with a disjoint unmarked edge set. -/
theorem Trace.run_red_connected {n : ℕ} {tr : Trace n} {s : Snapshot} {w : Weight}
    (h : tr.run = some s) (hFinish : terminal s.front = [w])
    (hPos : 0 < s.weight.1) : Connected (tr.piece true) := by
  have hg := tr.run_geometry h
  have he := congrArg Prod.fst hg.2
  rw [he] at hPos
  have hR : (tr.piece true).Nonempty := Finset.card_pos.mp hPos
  have hInv := tr.run_red_invariant h
  cases e : s.phase
  · have hr := hInv.1 e
    rw [hr] at hR
    exact False.elim (Finset.not_nonempty_empty hR)
  · have hQuery : s.front ≠ .markedSeparate := by
      intro hBad
      have := terminal_separate_eq_empty _ hBad
      rw [this] at hFinish
      contradiction
    exact red_connected_of_end (tr.red_has_mark (tr.run_monochromatic h)) (hInv.2.1 e)
      (hg.1 ▸ hQuery) hR
  · exact hInv.2.2 e hR

#print axioms Trace.run_red_connected

end LadderMark

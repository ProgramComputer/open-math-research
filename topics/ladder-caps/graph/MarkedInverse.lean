import MarkedRunRed
import MarkedColors

namespace LadderMark
open Six

private theorem append_mono (c : Choice) (n : ℕ) (A : Piece) :
    A ⊆ c.append n A := by
  intro e he
  simp only [Choice.append,mem_insertIf]
  exact Or.inr (Or.inr (Or.inr he))

private theorem usesSite_mono {A B : Piece} {v : Site} (h : A ⊆ B) :
    usesSite A v → usesSite B v := fun ⟨e,he,ht⟩ => ⟨e,h he,ht⟩

private theorem Trace.phase_during_iff {n : ℕ} {tr : Trace n} {s : Snapshot}
    (h : tr.run = some s) : s.phase = .during ↔ tr.mask ≠ (false,false) := by
  cases tr with
  | initial m r =>
    cases hStep : step .empty m (false,false,r) with
    | none => simp [Trace.run,hStep] at h
    | some dw =>
      simp only [Trace.run,hStep,Option.map_some,Option.some.injEq] at h
      rw [← h]
      by_cases hm : m = (false,false) <;> simp [Trace.mask,firstPhase,hm]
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
          cases ho : old.phase <;> by_cases hm : m = (false,false) <;>
            simp [Phase.next,ho,hm] at hPhase <;> simp [← hPhase,Trace.mask,hm]

private theorem mask_nonempty_of_has {m : Mask} {i : Bool}
    (h : m.has i = true) : m ≠ (false,false) := by
  rintro rfl
  cases i <;> contradiction

private theorem Trace.exit_no_new_red {n : ℕ} {prev : Trace n} {m : Mask} {c : Choice}
    (hMono : (Trace.extend prev m c).monochromatic) (hm : m = (false,false)) :
    (Trace.extend prev m c).piece true = prev.piece true := by
  subst m
  change (c.restrictMask prev.mask (false,false) true).append n (prev.piece true) = _
  obtain ⟨x,y,z⟩ := c
  dsimp only [Trace.monochromatic] at hMono
  rcases hMono with ⟨_, hx, hy, _⟩
  cases x <;> cases y <;> cases z <;>
    simp_all [Choice.restrictMask,Choice.append,Mask.has,insertIf]

private theorem red_uses_site_of_no_ghost_at_exit {A B : Piece} {m : Mask}
    {n : ℕ} {i : Bool} (hRed : ∀ i, usesSite B (n,i) → m.has i = true)
    (hRest : (rest B (n,false) (n,true)).card = 0)
    (hEnd : observeColors A B m n ≠ .markedSeparate)
    (hPos : B.Nonempty) (hi : m.has i = true) : usesSite B (n,i) := by
  by_contra he
  have hw : whiteAt (observe B (n,false) (n,true)) i = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hv := (observe_active_iff B (n,false) (n,true) i).mp h
    exact he (by cases i <;> exact hv)
  have hMarked : (observeColors A B m n).marked i = true := by
    rwa [observeColors_marked]
  have hZero := ghost_at_end (redCompatible_observeColors hRed) hMarked hw hEnd
  have hCard := finish_count B (n,false) (n,true)
  rw [hRest,hZero,Nat.zero_add] at hCard
  obtain ⟨e,he⟩ := hPos
  rw [← edges_blocks B] at he
  obtain ⟨Q,hQ,_⟩ := mem_edges.mp he
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨Q,hQ⟩)) hCard

private theorem Trace.continuing_mark_incident {n : ℕ} {prev : Trace n} {old : Snapshot}
    {i : Bool} {m : Mask} {c : Choice} (hp : prev.run = some old)
    (hStep : (step old.front m c).isSome = true) (hm : m ≠ (false,false))
    (hi : prev.mask.has i = true) : usesSite ((Trace.extend prev m c).piece true) (n,i) := by
  by_cases hSite : usesSite (prev.piece true) (n,i)
  · exact usesSite_mono (append_mono _ _ _) hSite
  have hw : whiteAt (observe (prev.piece true) (n,false) (n,true)) i = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hv := (observe_active_iff (prev.piece true) (n,false) (n,true) i).mp h
    exact hSite (by cases i <;> exact hv)
  rw [(prev.run_geometry hp).1] at hStep
  have hMarked : (observeColors (prev.piece false) (prev.piece true) prev.mask n).marked i = true := by
    rwa [observeColors_marked]
  have hRail := ghost_forces_rail (redCompatible_observeColors
    (prev.red_has_mark (prev.run_monochromatic hp))) hm hStep hMarked hw
  refine ⟨rail n i,?_,Or.inl rfl⟩
  change rail n i ∈ (c.restrictMask prev.mask m true).append n (prev.piece true)
  cases i <;> simp [Choice.append,Choice.restrictMask,mem_insertIf,hi] at hRail ⊢
  · simp [hRail]
  · simp [hRail]

/-- During a run every strictly earlier mark is incident to a red edge,
unless the run has already exited with no red edges at all. -/
private theorem Trace.past_marks_incident {n : ℕ} {tr : Trace n} {s : Snapshot}
    (h : tr.run = some s) (hPos : s.phase = .after → (tr.piece true).Nonempty)
    {v : Site} (hv : v.1 < n) (hi : tr.color v = true) :
    usesSite (tr.piece true) v := by
  induction tr generalizing s with
  | initial m r => omega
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
          have hStepSome : (step old.front m c).isSome = true := by simp [hStep]
          have hOldColor : prev.color v = true := by
            simpa [Trace.color,Nat.ne_of_lt hv] using hi
          simp only [Trace.run,hPrev,hPhase,hStep,Option.bind_some,
            Option.map_some,Option.some.injEq] at h
          subst s
          have hPosOld (ha : old.phase = .after) : (prev.piece true).Nonempty := by
            by_cases hm : m = (false,false)
            · have hp : p = .after := by simpa [Phase.next,ha,hm] using hPhase.symm
              simpa only [Trace.exit_no_new_red hMono hm] using hPos hp
            · simp [Phase.next,ha,hm] at hPhase
          by_cases hPast : v.1 < n
          · exact usesSite_mono (append_mono _ _ _) (ih hPrev hPosOld hPast hOldColor)
          have he : v = (n,v.2) := Prod.ext (by omega) rfl
          rw [he,prev.color_front] at hOldColor
          rw [he]
          by_cases hm : m = (false,false)
          · have hDuring := (prev.phase_during_iff hPrev).mpr (mask_nonempty_of_has hOldColor)
            have hp : p = .after := by simpa [Phase.next,hDuring,hm] using hPhase.symm
            have heq := Trace.exit_no_new_red hMono hm
            have hNonempty := heq ▸ hPos hp
            have hEnd : old.front ≠ .markedSeparate := by
              intro hbad
              rw [hm,hbad] at hStepSome
              have hbadStep := ((step_success_iff _ _ _).mp hStepSome).2
              change false = true at hbadStep
              contradiction
            have hGeo := (prev.run_geometry hPrev).1
            rw [heq]
            exact red_uses_site_of_no_ghost_at_exit (prev.red_has_mark
              (prev.run_monochromatic hPrev)) ((prev.run_red_invariant hPrev).2.1 hDuring)
              (hGeo ▸ hEnd) hNonempty hOldColor
          · exact Trace.continuing_mark_incident hPrev hStepSome hm hOldColor

theorem Trace.accepted_marks_iff {n : ℕ} {tr : Trace n} {s : Snapshot} {w : Weight}
    (h : tr.run = some s) (hFinish : terminal s.front = [w])
    (hPos : (tr.piece true).Nonempty) {v : Site} (hv : v.1 ≤ n) :
    tr.color v = true ↔ usesSite (tr.piece true) v := by
  refine ⟨?_,tr.usesSite_has_color (tr.run_monochromatic h) true v⟩
  intro hi
  by_cases hPast : v.1 < n
  · exact tr.past_marks_incident h (fun _ => hPos) hPast hi
  have he : v = (n,v.2) := Prod.ext (by omega) rfl
  rw [he,tr.color_front] at hi
  rw [he]
  have hDuring := (tr.phase_during_iff h).mpr (mask_nonempty_of_has hi)
  have hEnd : s.front ≠ .markedSeparate := by
    intro he
    rw [terminal_separate_eq_empty _ he] at hFinish
    contradiction
  exact red_uses_site_of_no_ghost_at_exit (tr.red_has_mark
    (tr.run_monochromatic h)) ((tr.run_red_invariant h).2.1 hDuring)
    ((tr.run_geometry h).1 ▸ hEnd) hPos hi

private theorem prefix_append {A : Piece} {n : ℕ}
    (hA : A ⊆ grid (n+1)) (c : Choice) : prefixEdges (c.append n A) n = A := by
  ext e
  simp only [mem_prefixEdges,Choice.append,mem_insertIf]
  constructor
  · rintro ⟨⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | h, _, he⟩
    · exact (Nat.not_succ_le_self _ he).elim
    · exact (Nat.not_succ_le_self _ he).elim
    · exact (Nat.not_succ_le_self _ he).elim
    · exact h
  · intro he
    obtain ⟨h₁,h₂⟩ := grid_endpoints_lt (hA he)
    exact ⟨Or.inr (Or.inr (Or.inr he)),Nat.le_of_lt_succ h₁,Nat.le_of_lt_succ h₂⟩

private theorem Choice.append_union_restricted (old new : Mask) (c : Choice) (n : ℕ)
    (A B : Piece) :
    (c.restrictMask old new true).append n A ∪
        (c.restrictMask old new false).append n B = c.append n (A ∪ B) := by
  ext e
  rcases old with ⟨a,b⟩
  rcases new with ⟨d,f⟩
  cases a <;> cases b <;> cases d <;>
    simp [Choice.restrictMask,Mask.has,Choice.append,mem_insertIf] <;> tauto

private theorem choiceAt_append {A : Piece} {n : ℕ} (hA : A ⊆ grid (n+1))
    (c : Choice) : choiceAt (c.append n A) n = c := by
  have hN (i : Bool) : rail n i ∉ A := fun h =>
    Nat.lt_irrefl _ (grid_endpoints_lt (hA h)).2
  have hR : rung (n+1) ∉ A := fun h =>
    Nat.lt_irrefl _ (grid_endpoints_lt (hA h)).2
  simp only [rail] at hN
  simp only [rung] at hR
  rcases c with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> simp [choiceAt,Choice.append,mem_insertIf,hN,hR,rail,rung]

private theorem read_mask {n : ℕ} (tr : Trace n) (R : Piece)
    (hColor : ∀ v : Site, v.1 ≤ n → (tr.color v = true ↔ usesSite R v)) :
    maskAt R n = tr.mask := by
  have hb (i : Bool) : (maskAt R n).has i = tr.mask.has i := by
    apply Bool.eq_iff_iff.mpr
    rw [maskAt_has,← tr.color_front]
    exact (hColor (n,i) (Nat.le_refl n)).symm
  exact Prod.ext (hb false) (hb true)

private theorem prefix_read {n : ℕ} (tr : Trace n) (R W : Piece)
    (hColor : ∀ v : Site, v.1 ≤ n → (tr.color v = true ↔ usesSite R v))
    (hR : prefixEdges R n = tr.piece true) (hW : prefixEdges W n = tr.piece false) :
    encode R W n = tr := by
  induction tr with
  | initial m r =>
    have hMask : maskAt R 0 = m := read_mask (.initial m r) R hColor
    have hMem : rung 0 ∈ R ∪ W ↔ r = true := by
      have br : rung 0 ∈ R ↔ rung 0 ∈ prefixEdges R 0 := by
        simp [mem_prefixEdges,rung]
      have bw : rung 0 ∈ W ↔ rung 0 ∈ prefixEdges W 0 := by
        simp [mem_prefixEdges,rung]
      simp only [Finset.mem_union,br,bw]
      rw [hR,hW]
      cases hb : m.has false <;> simp [Trace.piece,firstGraph,mem_insertIf,hb,Bool.and_true]
    have hr : decide (rung 0 ∈ R ∪ W) = r := Bool.eq_iff_iff.mpr (by simpa using hMem)
    rw [encode,hMask,hr]
  | @extend n prev m c ih =>
    have hMask : maskAt R (n+1) = m := read_mask (.extend prev m c) R hColor
    have hPrefix (red : Bool) :
        prefixEdges ((Trace.extend prev m c).piece red) n = prev.piece red := by
      exact prefix_append (prev.piece_subset_grid red) _
    have hR' : prefixEdges R n = prev.piece true := by
      rw [← prefixEdges_idem (Nat.le_succ n),hR,hPrefix]
    have hW' : prefixEdges W n = prev.piece false := by
      rw [← prefixEdges_idem (Nat.le_succ n),hW,hPrefix]
    have hPrev := ih (fun v hv => by
      simpa [Trace.color,Nat.ne_of_lt (Nat.lt_succ_of_le hv)] using
        hColor v (hv.trans (Nat.le_succ n))) hR' hW'
    have hChoices : choiceAt (R ∪ W) n = c := by
      have hb (A : Piece) :
          choiceAt A n = choiceAt (prefixEdges A (n+1)) n := by
        have ht (i : Bool) :
            rail n i ∈ prefixEdges A (n+1) ↔ rail n i ∈ A := by simp [mem_prefixEdges,rail]
        have hr : rung (n+1) ∈ prefixEdges A (n+1) ↔ rung (n+1) ∈ A := by
          simp [mem_prefixEdges,rung]
        simp [choiceAt,ht,hr]
      have hu : prefixEdges (R ∪ W) (n+1) =
          prefixEdges R (n+1) ∪ prefixEdges W (n+1) := by
        ext e
        simp only [mem_prefixEdges,Finset.mem_union]
        tauto
      rw [hb,hu,hR,hW]
      simp only [Trace.piece,Choice.append_union_restricted]
      exact choiceAt_append
        (Finset.union_subset (prev.piece_subset_grid true) (prev.piece_subset_grid false)) c
    rw [encode,hPrev,hMask,hChoices]

theorem Trace.accepted_encode {n : ℕ} {tr : Trace n} {s : Snapshot} {w : Weight}
    (h : tr.run = some s) (hFinish : terminal s.front = [w])
    (hPos : (tr.piece true).Nonempty) :
    encode (tr.piece true) (tr.piece false) n = tr :=
  prefix_read tr _ _ (fun _ hv => tr.accepted_marks_iff h hFinish hPos hv)
    (prefix_of_full_grid (tr.piece_subset_grid true))
    (prefix_of_full_grid (tr.piece_subset_grid false))

theorem Trace.terminal_geometry {n : ℕ} {tr : Trace n} {s : Snapshot} {w : Weight}
    (h : tr.run = some s) (hFinish : terminal s.front = [w]) :
    (s.weight.1 + w.1, s.weight.2 + w.2) =
      ((tr.piece true).card,(blocks (tr.piece false)).card) := by
  obtain ⟨hf,hw⟩ := tr.run_geometry h
  have hCount := terminal_white_blocks (tr.white_avoids_mark (tr.run_monochromatic h))
    (hf ▸ hFinish)
  rw [hw,(terminal_weight hFinish).1,hCount,Nat.add_zero]

#print axioms Trace.accepted_marks_iff
#print axioms Trace.accepted_encode
#print axioms Trace.terminal_geometry

end LadderMark

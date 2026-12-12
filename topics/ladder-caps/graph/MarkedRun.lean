import MarkedTrace
import MarkedPhase

namespace LadderMark

open Six

structure Snapshot where
  phase : Phase
  front : Boundary
  weight : Weight

def firstPhase (m : Mask) : Phase :=
  if m = (false,false) then .before else .during

def Trace.run : {n : ℕ} → Trace n → Option Snapshot
  | _, .initial m r =>
      (step .empty m (false,false,r)).map fun dw => ⟨firstPhase m,dw.1,dw.2⟩
  | _, .extend prev m c =>
      prev.run.bind fun s => (s.phase.next m).bind fun p =>
        (step s.front m c).map fun dw =>
          ⟨p,dw.1,(s.weight.1+dw.2.1,s.weight.2+dw.2.2)⟩

private theorem first_mono_literal {R W : Piece} (h : ¬ meets R W) :
    mono .empty (maskAt R 0) (false,false,decide (rung 0 ∈ R ∪ W)) = true := by
  rw [mono_iff_color_match]
  simp only [Bool.false_eq_true, false_implies, true_and, decide_eq_true_eq]
  intro hmem
  rcases Finset.mem_union.mp hmem with hR | hW
  · rw [maskAt_has.mpr ⟨_, hR, Or.inl rfl⟩, maskAt_has.mpr ⟨_, hR, Or.inr rfl⟩]
  · have hNo (i : Bool) : (maskAt R 0).has i = false := by
      cases e : (maskAt R 0).has i
      · rfl
      · have ht : touches (rung 0) (0,i) := by
          cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact (h ⟨_,maskAt_has.mp e,⟨_,hW,ht⟩⟩).elim
    rw [hNo false,hNo true]

theorem first_red_card (m : Mask) (r : Bool) :
    (firstGraph m r true).card =
      (Choice.restrict (false,false,r) .empty m true).edges.length := by
  unfold firstGraph Choice.restrict
  cases h : r && (m.has false == true) <;> simp [h,insertIf,Choice.edges]

theorem first_rest_zero (m : Mask) (r : Bool) :
    (rest (firstGraph m r false) (0,false) (0,true)).card = 0 := by
  unfold firstGraph
  cases h : r && (m.has false == false)
  · simp [h,insertIf,rest,blocks_empty]
  · have hc := Connected.one (rung 0)
    have hblock := blocks_singleton_of_connected hc
    have hx : ({rung 0} : Piece) ∈ blocks ({rung 0} : Piece) := by rw [hblock]; simp
    have hp := part_eq hx (x := (0,false)) ⟨rung 0, Finset.mem_singleton_self _, Or.inl rfl⟩
    simp [h,insertIf,rest,hblock,hp]

/-- A connected nonempty red edge set and its unmarked complement produce
a successful trace at every prefix. Its two accumulated exponents are the
red edge count and the number of white blocks already closed. -/
theorem run_encode {R W : Piece} {N : ℕ}
    (hR : R ⊆ grid N) (hW : W ⊆ grid N) (hC : Connected R) (hD : ¬ meets R W) (n : ℕ) :
    (encode R W n).run =
      some ⟨phaseAt R n,
        observeColors (prefixEdges W n) (prefixEdges R n) (maskAt R n) n,
        ((prefixEdges R n).card, (rest (prefixEdges W n) (n,false) (n,true)).card)⟩ := by
  induction n with
  | zero =>
    let m := maskAt R 0
    let r := decide (rung 0 ∈ R ∪ W)
    have hp : persists .empty m (false,false,r) = true := by
      simp [persists,Boundary.marked]
    have hs := (step_success_iff .empty m (false,false,r)).mpr ⟨first_mono_literal hD,hp⟩
    cases he : step .empty m (false,false,r) with
    | none =>
      rw [he] at hs
      contradiction
    | some dw =>
      obtain ⟨d,w⟩ := dw
      have hob := firstGraph_observe he
      have hcount := step_weight_red_edges he
      rw [← first_red_card] at hcount
      have hbase := encode_recovers_prefixes hR hW hD 0
      change firstGraph m r true = _ ∧ firstGraph m r false = _ at hbase
      have hr := first_rest_zero m r
      rw [hbase.1,hbase.2] at hob
      rw [hbase.1] at hcount
      rw [hbase.2] at hr
      change Option.map (fun dw => Snapshot.mk (firstPhase m) dw.1 dw.2)
          (step .empty m (false,false,r)) = _
      rw [he]
      simp only [Option.map_some]
      have hWeight : w = ((prefixEdges R 0).card,
          (rest (prefixEdges W 0) (0,false) (0,true)).card) :=
        Prod.ext hcount (hob.2.trans hr.symm)
      rw [hWeight,hob.1,phase_initial]
      rfl
  | succ n ih =>
    let b := observeColors (prefixEdges W n) (prefixEdges R n) (maskAt R n) n
    let b' := observeColors (prefixEdges W (n+1)) (prefixEdges R (n+1)) (maskAt R (n+1)) (n+1)
    let c := choiceAt (R ∪ W) n
    obtain ⟨w,hw,hwhite⟩ := literal_step (n := n) hR hW hC hD
    have hcount := step_weight_red_edges hw
    have hChoice := (restrict_literal_choice (n := n) hD).1
    change c.restrict b (maskAt R (n+1)) true = choiceAt R n at hChoice
    rw [hChoice] at hcount
    have hc := append_card (prefix_subset_grid hR (n := n)) (choiceAt R n)
    rw [prefix_append_choice hR,← hcount] at hc
    have hp := literal_phase_next (n := n) hR hC
    simp only [encode,Trace.run,ih,Option.bind_some]
    rw [hp]
    simp only [Option.bind_some]
    change
      (step b (maskAt R (n+1)) c).map (fun dw =>
        Snapshot.mk (phaseAt R (n+1)) dw.1
          ((prefixEdges R n).card+dw.2.1,(rest (prefixEdges W n) (n,false) (n,true)).card+dw.2.2)) =
      some ⟨phaseAt R (n+1),b',((prefixEdges R (n+1)).card,
        (rest (prefixEdges W (n+1)) (n+1,false) (n+1,true)).card)⟩
    rw [hw]
    simp only [Option.map_some]
    rw [← hc,← hwhite]

#print axioms run_encode

end LadderMark

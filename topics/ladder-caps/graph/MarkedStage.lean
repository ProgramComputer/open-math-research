import MarkedRunRed
import LadderMarkTransfer

namespace LadderMark

def compress : Phase → Boundary → Option Stage
  | .before, .empty => some (.before .empty)
  | .before, .single _ => some (.before .single)
  | .before, .separate => some (.before .separate)
  | .before, .joined => some (.before .joined)
  | .during, .markedIdle _ => some (.during .idle)
  | .during, .markedActive _ => some (.during .active)
  | .during, .markedJoined => some (.during .joined)
  | .during, .markedSeparate => some (.during .separate)
  | .after, .empty => some (.after .empty)
  | .after, .single _ => some (.after .single)
  | .after, .separate => some (.after .separate)
  | .after, .joined => some (.after .joined)
  | _, _ => none

def Snapshot.stage (s : Snapshot) : Option Stage := compress s.phase s.front

def Snapshot.addWeight (s : Snapshot) (w : Weight) : Weight :=
  (s.weight.1 + w.1,s.weight.2 + w.2)

def startAt (mr : Mask × Bool) : Option Snapshot :=
  (step .empty mr.1 (false,false,mr.2)).map fun dw => ⟨firstPhase mr.1,dw.1,dw.2⟩

def nextAt (old : Snapshot) (mc : Mask × Choice) : Option Snapshot :=
  (old.phase.next mc.1).bind fun phase =>
    (step old.front mc.1 mc.2).map fun dw => ⟨phase,dw.1,old.addWeight dw.2⟩

def selectWeight (dst : Stage) (s : Snapshot) : Option Weight :=
  if s.stage = some dst then some s.weight else none

def initialInputs : List (Mask × Bool) := masks.product [false,true]
def stepInputs : List (Mask × Choice) := masks.product choices

theorem initialInputs_nodup : initialInputs.Nodup := by decide
theorem stepInputs_nodup : stepInputs.Nodup := by decide
theorem stages_nodup : stages.Nodup := by decide

theorem mem_initialInputs (mr : Mask × Bool) : mr ∈ initialInputs := by
  obtain ⟨⟨a,b⟩,r⟩ := mr
  cases a <;> cases b <;> cases r <;> decide

theorem mem_stepInputs (mc : Mask × Choice) : mc ∈ stepInputs := by
  obtain ⟨⟨a,b⟩,x,y,z⟩ := mc
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> decide

theorem mem_stages (s : Stage) : s ∈ stages := by
  cases s <;> rename_i a <;> cases a <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem initial_stage (dst : Stage) :
    (initialInputs.filterMap fun mr => (startAt mr).bind (selectWeight dst)).Perm
      (startWeights dst) := by
  cases dst <;> rename_i a <;> cases a <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem step_stage_checked (p : Phase) (b : Boundary) (dst : Stage) :
    (match compress p b with
     | none => True
     | some src =>
       (stepInputs.filterMap fun mc => (nextAt ⟨p,b,(0,0)⟩ mc).bind (selectWeight dst)).Perm
         (stepWeights src dst)) := by
  cases p <;> cases b <;> cases dst <;> rename_i a <;> cases a
  all_goals simp only [compress]
  all_goals first | exact True.intro | cases ‹Bool› <;> decide | decide

theorem step_stage {p : Phase} {b : Boundary} {src : Stage}
    (hs : compress p b = some src) (dst : Stage) :
    (stepInputs.filterMap fun mc => (nextAt ⟨p,b,(0,0)⟩ mc).bind (selectWeight dst)).Perm
      (stepWeights src dst) := by
  have h := step_stage_checked p b dst
  rwa [hs] at h

def finishAt (p : Phase) (b : Boundary) : List Weight :=
  if p = .before then [] else terminal b

theorem finish_stage {p : Phase} {b : Boundary} {src : Stage}
    (hs : compress p b = some src) : (finishAt p b).Perm (finishWeights src) := by
  cases p <;> cases b <;> simp [compress] at hs
  all_goals subst src; first | decide | cases ‹Bool› <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem initial_stage_compatible (mr : Mask × Bool) :
    ∀ s ∈ startAt mr, s.stage.isSome = true := by
  obtain ⟨⟨a,b⟩,r⟩ := mr
  cases a <;> cases b <;> cases r <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem step_stage_compatible_check (p : Phase) (b : Boundary) (mc : Mask × Choice) :
    ∀ s ∈ nextAt ⟨p,b,(0,0)⟩ mc, s.stage.isSome = true := by
  obtain ⟨⟨a,b'⟩,x,y,z⟩ := mc
  cases p <;> cases b <;> cases a <;> cases b' <;> cases x <;> cases y <;> cases z
  all_goals first | cases ‹Bool› <;> decide | decide

theorem stage_compatible {n : ℕ} {tr : Trace n} {s : Snapshot}
    (h : tr.run = some s) : s.stage.isSome = true := by
  cases tr with
  | initial m r =>
    exact initial_stage_compatible (m,r) s h
  | extend prev m c =>
    cases hp : prev.run with
    | none => simp [Trace.run,hp] at h
    | some old =>
      cases hphase : old.phase.next m with
      | none => simp [Trace.run,hp,hphase] at h
      | some p =>
        cases hstep : step old.front m c with
        | none => simp [Trace.run,hp,hphase,hstep] at h
        | some dw =>
          simp only [Trace.run,hp,hphase,hstep,Option.bind_some,Option.map_some,Option.some.injEq] at h
          rw [← h]
          apply step_stage_compatible_check old.phase old.front (m,c)
            ⟨p,dw.1,(0 + dw.2.1,0 + dw.2.2)⟩
          simp [nextAt,hphase,hstep,Snapshot.addWeight]

#print axioms initial_stage
#print axioms step_stage
#print axioms finish_stage
#print axioms stage_compatible

end LadderMark

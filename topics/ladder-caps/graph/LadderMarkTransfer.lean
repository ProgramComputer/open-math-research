import MarkedLocal
import Mathlib.Algebra.Polynomial.Basic

namespace LadderMark

open Polynomial

inductive Ordinary
  | empty | single | separate | joined
  deriving DecidableEq, Repr

inductive OpenMark
  | idle | active | joined | separate
  deriving DecidableEq, Repr

inductive Stage
  | before : Ordinary → Stage
  | during : OpenMark → Stage
  | after : Ordinary → Stage
  deriving DecidableEq, Repr

def Ordinary.kind : Ordinary → Kind
  | .empty => .empty
  | .single => .single
  | .separate => .separate
  | .joined => .joined

def OpenMark.kind : OpenMark → Kind
  | .idle => .markedIdle
  | .active => .markedActive
  | .joined => .markedJoined
  | .separate => .markedSeparate

def Stage.kind : Stage → Kind
  | .before a | .after a => a.kind
  | .during a => a.kind

def stages : List Stage :=
  [.before .empty, .before .single, .before .separate, .before .joined,
    .during .idle, .during .active, .during .joined, .during .separate,
    .after .empty, .after .single, .after .separate, .after .joined]

def Ordinary.idx : Ordinary → ℕ
  | .empty => 0
  | .single => 1
  | .separate => 2
  | .joined => 3

def OpenMark.idx : OpenMark → ℕ
  | .idle => 0
  | .active => 1
  | .joined => 2
  | .separate => 3

def Stage.idx : Stage → ℕ
  | .before a => a.idx
  | .during a => 4 + a.idx
  | .after a => 8 + a.idx

theorem stages_getElem?_idx (s : Stage) : stages[s.idx]? = some s := by
  cases s <;> rename_i i <;> cases i <;> rfl

def stepWeights (src dst : Stage) : List Weight :=
  match src, dst with
  | .before _, .before _ | .before _, .during _
  | .during _, .during _ | .during _, .after _
  | .after _, .after _ => table src.kind dst.kind
  | _, _ => []

def startWeights (s : Stage) : List Weight :=
  match s with
  | .after _ => []
  | _ => initialTable s.kind

def finishWeights (s : Stage) : List Weight :=
  match s with
  | .before _ => []
  | _ => terminalTable s.kind

private theorem table_red_le (src dst : Kind) {w : Weight}
    (hw : w ∈ table src dst) : w.1 ≤ 3 := by
  cases src <;> cases dst <;> simp [table] at hw <;> grind

theorem step_closed_le (src dst : Stage) {w : Weight}
    (hw : w ∈ stepWeights src dst) : w.2 ≤ 2 := by
  cases src <;> cases dst <;> rename_i a b <;> cases a <;> cases b <;>
    simp [stepWeights, Stage.kind, Ordinary.kind, OpenMark.kind, table] at hw <;> grind

theorem step_red_le (src dst : Stage) {w : Weight} (hw : w ∈ stepWeights src dst) :
    w.1 ≤ 3 := by
  cases src <;> cases dst <;> simp [stepWeights] at hw
  all_goals exact table_red_le _ _ hw

theorem start_red_le (s : Stage) {w : Weight} (hw : w ∈ startWeights s) : w.1 ≤ 1 := by
  cases s <;> rename_i a <;> cases a <;>
    simp [startWeights, Stage.kind, Ordinary.kind, OpenMark.kind, initialTable] at hw <;> grind

theorem start_closed_le (s : Stage) {w : Weight} (hw : w ∈ startWeights s) : w.2 ≤ 2 := by
  cases s <;> rename_i a <;> cases a <;>
    simp [startWeights, Stage.kind, Ordinary.kind, OpenMark.kind, initialTable] at hw <;> grind

theorem finish_red_eq (s : Stage) {w : Weight} (hw : w ∈ finishWeights s) : w.1 = 0 := by
  cases s <;> rename_i a <;> cases a <;>
    simp [finishWeights, Stage.kind, Ordinary.kind, OpenMark.kind, terminalTable] at hw <;> grind

theorem finish_closed_le (s : Stage) {w : Weight} (hw : w ∈ finishWeights s) : w.2 ≤ 2 := by
  cases s <;> rename_i a <;> cases a <;>
    simp [finishWeights, Stage.kind, Ordinary.kind, OpenMark.kind, terminalTable] at hw <;> grind

/-- The variable `X` in the outer polynomial counts marked edges. Its
coefficient ring holds the independent unmarked-component variable `t`. -/
noncomputable def rowU {R : Type*} [CommSemiring R] (t : R) : ℕ → Stage → R[X]
  | 0, dst => ((startWeights dst).map fun w => C (t ^ w.2) * X ^ w.1).sum
  | n + 1, dst => (stages.map fun src =>
      ((stepWeights src dst).map fun w => C (t ^ w.2) * X ^ w.1 * rowU t n src).sum).sum

/-- Terminal fold of the marked recurrence. The row index is one less than
the number of ladder columns. -/
noncomputable def markedU {R : Type*} [CommSemiring R] (t : R) (n : ℕ) : R[X] :=
  (stages.map fun s =>
    ((finishWeights s).map fun w => C (t ^ w.2) * X ^ w.1 * rowU t n s).sum).sum

end LadderMark

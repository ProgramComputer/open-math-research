import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases

namespace LadderMark

/-- The oriented frontier observation. The argument in a single-site state
is the row of the active or marked site. -/
inductive Boundary
  | empty
  | single (row : Bool)
  | separate
  | joined
  | markedIdle (row : Bool)
  | markedActive (row : Bool)
  | markedJoined
  | markedSeparate
  deriving DecidableEq, Repr

/-- The observations used in the transfer after forgetting orientation. -/
inductive Kind
  | empty
  | single
  | separate
  | joined
  | markedIdle
  | markedActive
  | markedJoined
  | markedSeparate
  deriving DecidableEq, Repr

def Boundary.kind : Boundary → Kind
  | .empty => .empty
  | .single _ => .single
  | .separate => .separate
  | .joined => .joined
  | .markedIdle _ => .markedIdle
  | .markedActive _ => .markedActive
  | .markedJoined => .markedJoined
  | .markedSeparate => .markedSeparate

def Boundary.marked (b : Boundary) (row : Bool) : Bool :=
  match b with
  | .markedIdle r | .markedActive r => row == r
  | .markedJoined | .markedSeparate => true
  | _ => false

def Boundary.active (b : Boundary) (row : Bool) : Bool :=
  match b with
  | .single r => row == r
  | .markedActive r => row != r
  | .separate | .joined => true
  | _ => false

def Boundary.joined' : Boundary → Bool
  | .joined | .markedJoined => true
  | _ => false

/-- First coordinate distinguishes the old and new frontier. -/
abbrev Vertex := Bool × Bool
abbrev LocalEdge := Vertex × Vertex
abbrev Mask := Bool × Bool

def Mask.has (m : Mask) (r : Bool) : Bool := if r then m.2 else m.1

def vertices : List Vertex := [(false,false),(false,true),(true,false),(true,true)]
def rows : List Bool := [false,true]
def masks : List Mask := [(false,false),(false,true),(true,false),(true,true)]

/-- The first two bits select the rails and the third bit selects the rung. -/
abbrev Choice := Bool × Bool × Bool

def choices : List Choice :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

def Choice.edges (c : Choice) : List LocalEdge :=
  (if c.1 then [((false,false),(true,false))] else []) ++
  (if c.2.1 then [((false,true),(true,true))] else []) ++
  (if c.2.2 then [((true,false),(true,true))] else [])

def graph (b : Boundary) (c : Choice) : List LocalEdge :=
  if b.joined' then ((false,false),(false,true)) :: c.edges else c.edges

def color (b : Boundary) (m : Mask) (v : Vertex) : Bool :=
  if v.1 then m.has v.2 else b.marked v.2

def mono (b : Boundary) (m : Mask) (c : Choice) : Bool :=
  c.edges.all fun e => color b m e.1 == color b m e.2

def adj (g : List LocalEdge) (v w : Vertex) : Bool :=
  (v == w) || g.any (fun e => (e.1 == v && e.2 == w) || (e.1 == w && e.2 == v))

/-- On four vertices a simple path has at most three edges. Reflexive
steps pad shorter paths in this explicit connectivity test. -/
def reach (g : List LocalEdge) (v w : Vertex) : Bool :=
  vertices.any fun a => adj g v a && vertices.any fun d => adj g a d && adj g d w

def preservesMark (b : Boundary) (m : Mask) (g : List LocalEdge) : Bool :=
  if m == (false,false) then !(b.marked false && b.marked true) || b.joined'
  else rows.all fun r => !b.marked r || rows.any fun q => m.has q && reach g (false,r) (true,q)

def activeNew (b : Boundary) (c : Choice) (g : List LocalEdge) (r : Bool) : Bool :=
  (rows.any fun q => b.active q && reach g (false,q) (true,r)) ||
  (c.edges.any fun e => reach g e.1 (true,r))

def closeCount (b : Boundary) (g : List LocalEdge) : ℕ :=
  (rows.filter fun r => b.active r && !(r && b.joined') &&
    rows.all (fun q => !reach g (false,r) (true,q))).length

def observeNew (b : Boundary) (m : Mask) (c : Choice) (g : List LocalEdge) : Boundary :=
  let joined := reach g (true,false) (true,true)
  let active := activeNew b c g
  match m with
  | (true,true) => if joined then .markedJoined else .markedSeparate
  | (true,false) => if active true then .markedActive false else .markedIdle false
  | (false,true) => if active false then .markedActive true else .markedIdle true
  | (false,false) =>
      if joined then .joined
      else if active false then
        if active true then .separate else .single false
      else if active true then .single true else .empty

/-- Powers of the marked-edge and closed unmarked-component variables. -/
abbrev Weight := ℕ × ℕ

def step (b : Boundary) (m : Mask) (c : Choice) : Option (Boundary × Weight) :=
  let g := graph b c
  if mono b m c && preservesMark b m g then
    some (observeNew b m c g,
      ((c.edges.filter fun e => color b m e.1).length, closeCount b g))
  else none

def transition (b : Boundary) (k : Kind) : List Weight :=
  masks.flatMap fun m => choices.filterMap fun c =>
    (step b m c).bind fun (d,w) => if d.kind = k then some w else none

def initial (k : Kind) : List Weight :=
  masks.flatMap fun m => [false,true].filterMap fun rung =>
    (step .empty m (false,false,rung)).bind fun (d,w) =>
      if d.kind = k then some w else none

def terminal (b : Boundary) : List Weight :=
  match step b (false,false) (false,false,false) with
  | none => []
  | some (_,w) => [w]

/-- Monomials in the block transfer in the order M, R, X, T. A repeated
pair supplies a coefficient greater than one. -/
def table : Kind → Kind → List Weight
  | .empty, .empty => [(0,0)]
  | .empty, .single => [(0,0),(0,0)]
  | .empty, .separate => [(0,0)]
  | .empty, .joined => [(0,0),(0,0),(0,0),(0,0)]
  | .single, .empty => [(0,1)]
  | .single, .single => [(0,0),(0,1)]
  | .single, .separate => [(0,0)]
  | .single, .joined => [(0,0),(0,0),(0,1),(0,1)]
  | .separate, .empty => [(0,2)]
  | .separate, .single => [(0,1),(0,1)]
  | .separate, .separate => [(0,0)]
  | .separate, .joined => [(0,0),(0,1),(0,1),(0,2)]
  | .joined, .empty => [(0,1)]
  | .joined, .single => [(0,0),(0,0)]
  | .joined, .joined => [(0,0),(0,0),(0,0),(0,0),(0,1)]
  | .empty, .markedIdle => [(0,0),(0,0)]
  | .empty, .markedActive => [(0,0),(0,0)]
  | .empty, .markedJoined => [(1,0)]
  | .empty, .markedSeparate => [(0,0)]
  | .single, .markedIdle => [(0,1),(0,1)]
  | .single, .markedActive => [(0,0),(0,1)]
  | .single, .markedJoined => [(1,1)]
  | .single, .markedSeparate => [(0,1)]
  | .separate, .markedIdle => [(0,2),(0,2)]
  | .separate, .markedActive => [(0,1),(0,1)]
  | .separate, .markedJoined => [(1,2)]
  | .separate, .markedSeparate => [(0,2)]
  | .joined, .markedIdle => [(0,1),(0,1)]
  | .joined, .markedActive => [(0,0),(0,0)]
  | .joined, .markedJoined => [(1,1)]
  | .joined, .markedSeparate => [(0,1)]
  | .markedIdle, .empty => [(0,0)]
  | .markedIdle, .single => [(0,0)]
  | .markedIdle, .joined => [(0,0),(0,0)]
  | .markedActive, .empty => [(0,1)]
  | .markedActive, .single => [(0,0)]
  | .markedActive, .joined => [(0,0),(0,1)]
  | .markedJoined, .empty => [(0,0)]
  | .markedJoined, .joined => [(0,0)]
  | .markedIdle, .markedIdle => [(1,0)]
  | .markedIdle, .markedActive => [(1,0)]
  | .markedIdle, .markedJoined => [(2,0)]
  | .markedIdle, .markedSeparate => [(1,0)]
  | .markedActive, .markedIdle => [(1,1)]
  | .markedActive, .markedActive => [(1,0)]
  | .markedActive, .markedJoined => [(2,1)]
  | .markedActive, .markedSeparate => [(1,1)]
  | .markedJoined, .markedIdle => [(1,0),(1,0)]
  | .markedJoined, .markedJoined => [(2,0),(2,0),(2,0),(3,0)]
  | .markedJoined, .markedSeparate => [(1,0),(1,0)]
  | .markedSeparate, .markedJoined => [(3,0)]
  | .markedSeparate, .markedSeparate => [(2,0)]
  | _, _ => []

def initialTable : Kind → List Weight
  | .empty | .joined => [(0,0)]
  | .markedIdle => [(0,0),(0,0)]
  | .markedJoined => [(1,0)]
  | .markedSeparate => [(0,0)]
  | _ => []

def terminalTable : Kind → List Weight
  | .empty | .markedIdle | .markedJoined => [(0,0)]
  | .single | .joined | .markedActive => [(0,1)]
  | .separate => [(0,2)]
  | .markedSeparate => []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem transition_table (b : Boundary) (k : Kind) :
    (transition b k).Perm (table b.kind k) := by
  cases b <;> cases k
  all_goals first | cases ‹Bool› <;> decide | decide

theorem initial_table (k : Kind) : (initial k).Perm (initialTable k) := by
  cases k <;> decide

theorem terminal_table (b : Boundary) : (terminal b).Perm (terminalTable b.kind) := by
  cases b
  all_goals first | cases ‹Bool› <;> decide | decide

#print axioms transition_table
#print axioms initial_table
#print axioms terminal_table

end LadderMark

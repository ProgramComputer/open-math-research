import PackingGeometry

namespace LadderThree

/-- Batches indexed by starting column. Each piece is its list of edges
in increasing window-edge order, translated by the batch index. -/
abbrev Board := List (List (List WindowEdge))

def toBoard (p : Packing) : Board := p.map (List.map Piece.edges)

def orderedBatch : List (List WindowEdge) → Prop
  | [] | [_] => True
  | [e,g] => (edgeListFootprint e).1 = .top ∧ (edgeListFootprint g).1 = .bottom ∧
      (edgeListFootprint e).separated (edgeListFootprint g) = true
  | _ => False

def sites : List (List WindowEdge) → Footprint
  | [] => (.empty,.empty,.empty,.empty)
  | e :: es => (edgeListFootprint e).union (sites es)

def bit : Mask → Bool → ℕ
  | .empty, _ => 0
  | .both, _ => 1
  | .top, true | .bottom, false => 1
  | _, _ => 0

def column (v : Footprint) : ℕ → Mask
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | 3 => v.2.2.2
  | _ => .empty

/-- Number of starting columns whose edge sets cover the specified site.
Within a column, orderedBatch already requires disjoint pieces. -/
def covers : Board → ℕ → Bool → ℕ
  | [], _, _ => 0
  | b :: _, 0, row => bit (column (sites b) 0) row
  | b :: bs, j+1, row => bit (column (sites b) (j+1)) row + covers bs j row

/-- All pieces must be connected and correctly anchored. At every site,
including sites past the right boundary, test the total translated occupancy.
No transfer, recurrence or frontier appears in this definition. -/
def OnBoard (n : ℕ) (p : Board) : Prop :=
  p.length = n ∧ (∀ b ∈ p, ∀ e ∈ b, validPlacedEdges e) ∧
  (∀ b ∈ p, orderedBatch b) ∧
  ∀ j row, covers p j row ≤ if j < n then 1 else 0

theorem board_valid {n : ℕ} {p : Board} (h : OnBoard n p) :
    ∀ b ∈ p, ∀ e ∈ b, validPlacedEdges e := h.2.1
end LadderThree

import Packing

namespace LadderTwo

/-- Edges of the three-column window beginning at the first occupied column of a piece. -/
inductive WindowEdge
  | vertical0 | vertical1 | vertical2 | top01 | bottom01 | top12 | bottom12
  deriving DecidableEq, Repr

namespace WindowEdge

def rank : WindowEdge → ℕ
  | .vertical0 => 0
  | .vertical1 => 1
  | .vertical2 => 2
  | .top01 => 3
  | .bottom01 => 4
  | .top12 => 5
  | .bottom12 => 6

def footprint : WindowEdge → Footprint
  | .vertical0 => (.both, .empty, .empty)
  | .vertical1 => (.empty, .both, .empty)
  | .vertical2 => (.empty, .empty, .both)
  | .top01 => (.top, .top, .empty)
  | .bottom01 => (.bottom, .bottom, .empty)
  | .top12 => (.empty, .top, .top)
  | .bottom12 => (.empty, .bottom, .bottom)

end WindowEdge

/-- For a nonempty set of at most two distinct edges, connectedness says that in the
two-edge case the edges share a vertex. The edge list is in increasing rank order. -/
def validPlacedEdges : List WindowEdge → Prop
  | [e] => e.footprint.1 ≠ .empty
  | [e, f] => e.rank < f.rank ∧ e.footprint.separated f.footprint = false ∧
      (e.footprint.union f.footprint).1 ≠ .empty
  | _ => False

def Piece.edges : Piece → List WindowEdge
  | .vertical => [.vertical0]
  | .topEdge => [.top01]
  | .bottomEdge => [.bottom01]
  | .topPath => [.top01, .top12]
  | .bottomPath => [.bottom01, .bottom12]
  | .doubleFirstTop => [.vertical0, .top01]
  | .doubleFirstBottom => [.vertical0, .bottom01]
  | .doubleLastTop => [.vertical1, .top01]
  | .doubleLastBottom => [.vertical1, .bottom01]

def edgeListFootprint : List WindowEdge → Footprint
  | [] => (.empty, .empty, .empty)
  | e :: es => e.footprint.union (edgeListFootprint es)

theorem Piece.edges_footprint (p : Piece) : edgeListFootprint p.edges = p.footprint := by
  cases p <;> rfl

theorem Piece.edges_valid (p : Piece) : validPlacedEdges p.edges := by
  cases p <;> decide

theorem Piece.edges_injective : Function.Injective Piece.edges := by
  intro p q
  cases p <;> cases q <;> decide

private def allPieces : List Piece :=
  [.vertical, .topEdge, .bottomEdge, .topPath, .bottomPath, .doubleFirstTop,
   .doubleFirstBottom, .doubleLastTop, .doubleLastBottom]

private theorem mem_allPieces (p : Piece) : p ∈ allPieces := by
  cases p <;> decide

instance (es : List WindowEdge) : Decidable (validPlacedEdges es) := by
  rcases es with _ | ⟨e, _ | ⟨f, _ | ⟨g, es⟩⟩⟩ <;> unfold validPlacedEdges <;>
    infer_instance

set_option maxHeartbeats 1000000 in
theorem validPlacedEdges_iff (es : List WindowEdge) :
    validPlacedEdges es ↔ ∃ p : Piece, p.edges = es := by
  constructor
  · suffices es ∈ allPieces.map Piece.edges by
      intro _
      simpa only [List.mem_map] using this
    intro hv
    rcases es with _ | ⟨e, _ | ⟨f, _ | ⟨g, es⟩⟩⟩
    · exact False.elim hv
    · cases e <;> first | contradiction | decide
    · cases e <;> cases f <;> first | contradiction | decide
    · exact False.elim hv
  · rintro ⟨p, rfl⟩
    exact Piece.edges_valid p

end LadderTwo

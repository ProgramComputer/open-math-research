import Packing
import Mathlib.Data.List.Nodup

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

instance (es : List WindowEdge) : Decidable (validPlacedEdges es) := by
  rcases es with _ | ⟨e, _ | ⟨f, _ | ⟨g, es⟩⟩⟩ <;> unfold validPlacedEdges <;>
    infer_instance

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

set_option maxHeartbeats 1000000 in
theorem validPlacedEdges_iff (es : List WindowEdge) :
    validPlacedEdges es ↔ ∃ p : Piece, p.edges = es := by
  constructor
  · intro hv
    suffices es ∈ allPieces.map Piece.edges by
      obtain ⟨p, _, hp⟩ := List.mem_map.mp this
      exact ⟨p, hp⟩
    rcases es with _ | ⟨e, _ | ⟨f, _ | ⟨g, es⟩⟩⟩
    · exact False.elim hv
    · cases e <;> first | decide | (exfalso; revert hv; decide)
    · cases e <;> cases f <;> first | decide | (exfalso; revert hv; decide)
    · exact False.elim hv
  · rintro ⟨p, rfl⟩
    exact Piece.edges_valid p

/-- Each batch column occurs once in the enumerator. Starting columns order the batches,
and within a two-piece batch the row order is fixed. -/
theorem packings_nodup (n : ℕ) (f : Frontier) : (packings n f).Nodup := by
  induction n generalizing f with
  | zero =>
      simp only [packings]
      split <;> simp
  | succ n ih =>
      rw [packings, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro b _
        exact (ih _).map (fun _ _ h => (List.cons.inj h).2)
      · exact (choices_nodup.filter _).imp fun {_ _} h _ hl hr => by
          rcases List.mem_map.mp hl with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hr with ⟨_, _, eq⟩
          exact h (List.cons.inj eq).1.symm

/-- Legality in the left-to-right placement description. The frontier stores sites
of the current and next columns occupied by pieces with earlier starting columns.
Such pieces cannot reach the third column of the window. An empty frontier after
the last batch requires all sites of the selected pieces to be on the board. -/
def LegalPacking : ℕ → Frontier → Packing → Prop
  | 0, f, [] => f = emptyFrontier
  | n + 1, f, b :: bs =>
      batchWellFormed b = true ∧ clears f b = true ∧ LegalPacking n (advance f b) bs
  | _, _, _ => False

theorem LegalPacking.length_eq {n : ℕ} {f : Frontier} {p : Packing}
    (h : LegalPacking n f p) : p.length = n := by
  induction n generalizing f p with
  | zero =>
      cases p with
      | nil => rfl
      | cons b bs => exact False.elim h
  | succ n ih =>
      cases p with
      | nil => exact False.elim h
      | cons b bs =>
          have ht : LegalPacking n (advance f b) bs := h.2.2
          simp [ih ht]

theorem mem_packings_iff (n : ℕ) (f : Frontier) (p : Packing) :
    p ∈ packings n f ↔ LegalPacking n f p := by
  induction n generalizing f p with
  | zero =>
      cases p <;> by_cases h : f = emptyFrontier <;> simp [packings, LegalPacking, h]
  | succ n ih =>
      cases p <;> simp [packings, LegalPacking, List.mem_flatMap, List.mem_filter, mem_choices_iff, ih,
        and_assoc]


theorem pieceCount_eq_flatten_length (p : Packing) : pieceCount p = p.flatten.length := by
  induction p with
  | nil => rfl
  | cons b bs ih => simp [pieceCount, List.flatten_cons, ih]


end LadderTwo

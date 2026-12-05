import Packing
import Mathlib.Data.List.Nodup

namespace LadderThree

/-- Edges of the four-column window beginning at a piece's leftmost occupied column. -/
inductive WindowEdge
  | vertical0
  | vertical1
  | vertical2
  | vertical3
  | top01
  | bottom01
  | top12
  | bottom12
  | top23
  | bottom23
  deriving DecidableEq, Repr

instance : Fintype WindowEdge where
  elems := ([.vertical0, .vertical1, .vertical2, .vertical3, .top01, .bottom01, .top12, .bottom12, .top23, .bottom23] : List WindowEdge).toFinset
  complete x := by cases x <;> decide

namespace WindowEdge

def rank : WindowEdge → ℕ
  | .vertical0 => 0
  | .vertical1 => 1
  | .vertical2 => 2
  | .vertical3 => 3
  | .top01 => 4
  | .bottom01 => 5
  | .top12 => 6
  | .bottom12 => 7
  | .top23 => 8
  | .bottom23 => 9

def footprint : WindowEdge → Footprint
  | .vertical0 => (.both, .empty, .empty, .empty)
  | .vertical1 => (.empty, .both, .empty, .empty)
  | .vertical2 => (.empty, .empty, .both, .empty)
  | .vertical3 => (.empty, .empty, .empty, .both)
  | .top01 => (.top, .top, .empty, .empty)
  | .bottom01 => (.bottom, .bottom, .empty, .empty)
  | .top12 => (.empty, .top, .top, .empty)
  | .bottom12 => (.empty, .bottom, .bottom, .empty)
  | .top23 => (.empty, .empty, .top, .top)
  | .bottom23 => (.empty, .empty, .bottom, .bottom)

def meets (e f : WindowEdge) : Bool :=
  !e.footprint.separated f.footprint

end WindowEdge

/-- A connected edge set of size at most three meets column zero. Rank order
represents an unordered set. With three edges, connectedness requires at least
two of the three pairs to meet. -/
def validPlacedEdges : List WindowEdge → Prop
  | [e] => e.footprint.1 ≠ .empty
  | [e, f] => e.rank < f.rank ∧ e.meets f = true ∧
      (e.footprint.union f.footprint).1 ≠ .empty
  | [e, f, g] => e.rank < f.rank ∧ f.rank < g.rank ∧
      ((e.meets f && e.meets g) || (e.meets f && f.meets g) ||
        (e.meets g && f.meets g)) = true ∧
      (e.footprint.union (f.footprint.union g.footprint)).1 ≠ .empty
  | _ => False

instance (es : List WindowEdge) : Decidable (validPlacedEdges es) := by
  rcases es with _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, es⟩⟩⟩⟩ <;>
    unfold validPlacedEdges <;> infer_instance

def Piece.edges : Piece → List WindowEdge
  | .vertical0 => [.vertical0]
  | .top01 => [.top01]
  | .bottom01 => [.bottom01]
  | .vertical0Top01 => [.vertical0, .top01]
  | .vertical0Bottom01 => [.vertical0, .bottom01]
  | .vertical1Top01 => [.vertical1, .top01]
  | .vertical1Bottom01 => [.vertical1, .bottom01]
  | .top01Top12 => [.top01, .top12]
  | .bottom01Bottom12 => [.bottom01, .bottom12]
  | .vertical0Vertical1Top01 => [.vertical0, .vertical1, .top01]
  | .vertical0Vertical1Bottom01 => [.vertical0, .vertical1, .bottom01]
  | .vertical0Top01Bottom01 => [.vertical0, .top01, .bottom01]
  | .vertical0Top01Top12 => [.vertical0, .top01, .top12]
  | .vertical0Bottom01Bottom12 => [.vertical0, .bottom01, .bottom12]
  | .vertical1Top01Bottom01 => [.vertical1, .top01, .bottom01]
  | .vertical1Top01Top12 => [.vertical1, .top01, .top12]
  | .vertical1Top01Bottom12 => [.vertical1, .top01, .bottom12]
  | .vertical1Bottom01Top12 => [.vertical1, .bottom01, .top12]
  | .vertical1Bottom01Bottom12 => [.vertical1, .bottom01, .bottom12]
  | .vertical2Top01Top12 => [.vertical2, .top01, .top12]
  | .vertical2Bottom01Bottom12 => [.vertical2, .bottom01, .bottom12]
  | .top01Top12Top23 => [.top01, .top12, .top23]
  | .bottom01Bottom12Bottom23 => [.bottom01, .bottom12, .bottom23]

def edgeListFootprint : List WindowEdge → Footprint
  | [] => (.empty, .empty, .empty, .empty)
  | e :: es => e.footprint.union (edgeListFootprint es)

theorem Piece.edges_footprint (p : Piece) : edgeListFootprint p.edges = p.footprint := by
  cases p <;> rfl

theorem Piece.edges_valid (p : Piece) : validPlacedEdges p.edges := by
  cases p <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem Piece.edges_injective : Function.Injective Piece.edges := by
  have h : ∀ p q : Piece, p.edges = q.edges → p = q := by decide
  intro p q heq
  exact h p q heq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem one_edge_complete :
    ∀ e : WindowEdge, validPlacedEdges [e] → [e] ∈ Piece.all.map Piece.edges := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem two_edges_complete :
    ∀ e f : WindowEdge, validPlacedEdges [e, f] →
      [e, f] ∈ Piece.all.map Piece.edges := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem three_edges_complete :
    ∀ e f g : WindowEdge, validPlacedEdges [e, f, g] →
      [e, f, g] ∈ Piece.all.map Piece.edges := by decide

theorem validPlacedEdges_iff (es : List WindowEdge) :
    validPlacedEdges es ↔ ∃ p : Piece, p.edges = es := by
  constructor
  · intro hv
    suffices es ∈ Piece.all.map Piece.edges by
      obtain ⟨p, _, hp⟩ := List.mem_map.mp this
      exact ⟨p, hp⟩
    rcases es with _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, es⟩⟩⟩⟩
    · exact False.elim hv
    · exact one_edge_complete e hv
    · exact two_edges_complete e f hv
    · exact three_edges_complete e f g hv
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
of the current and next two columns occupied by pieces with earlier starting columns.
Such pieces cannot reach the fourth column of the window. An empty frontier after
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


end LadderThree

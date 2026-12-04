import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

namespace LadderTwo

/-- The occupied vertices of one ladder column. -/
inductive Mask
  | empty | top | bottom | both
  deriving DecidableEq, Repr

namespace Mask

def union : Mask → Mask → Mask
  | .empty, b => b
  | a, .empty => a
  | .top, .top => .top
  | .bottom, .bottom => .bottom
  | _, _ => .both

def separated : Mask → Mask → Bool
  | .empty, _ | _, .empty | .top, .bottom | .bottom, .top => true
  | _, _ => false

end Mask

/-- A piece up to horizontal translation, with its first occupied column at offset zero.
The corners are indexed by the single occupied row and whether the double column comes first. -/
inductive Piece
  | vertical | topEdge | bottomEdge | topPath | bottomPath
  | doubleFirstTop | doubleFirstBottom | doubleLastTop | doubleLastBottom
  deriving DecidableEq, Repr

abbrev Footprint := Mask × Mask × Mask
abbrev Frontier := Mask × Mask
abbrev Batch := List Piece
abbrev Packing := List Batch

def Piece.footprint : Piece → Footprint
  | .vertical => (.both, .empty, .empty)
  | .topEdge => (.top, .top, .empty)
  | .bottomEdge => (.bottom, .bottom, .empty)
  | .topPath => (.top, .top, .top)
  | .bottomPath => (.bottom, .bottom, .bottom)
  | .doubleFirstTop => (.both, .top, .empty)
  | .doubleFirstBottom => (.both, .bottom, .empty)
  | .doubleLastTop => (.top, .both, .empty)
  | .doubleLastBottom => (.bottom, .both, .empty)

def Footprint.union (a b : Footprint) : Footprint :=
  (a.1.union b.1, a.2.1.union b.2.1, a.2.2.union b.2.2)

def Footprint.separated (a b : Footprint) : Bool :=
  a.1.separated b.1 && a.2.1.separated b.2.1 && a.2.2.separated b.2.2

def batchFootprint : Batch → Footprint
  | [] => (.empty, .empty, .empty)
  | p :: ps => p.footprint.union (batchFootprint ps)

/-- There can be at most two pieces at a column. If there are two, the upper one comes first. -/
def batchWellFormed : Batch → Bool
  | [] | [_] => true
  | [p, q] => decide (p.footprint.1 = .top ∧ q.footprint.1 = .bottom) &&
      p.footprint.separated q.footprint
  | _ => false

def choices : List Batch :=
  [[], [.vertical], [.topEdge], [.bottomEdge], [.topPath], [.bottomPath],
   [.doubleFirstTop], [.doubleFirstBottom], [.doubleLastTop], [.doubleLastBottom],
   [.topEdge, .bottomEdge], [.topEdge, .bottomPath],
   [.topPath, .bottomEdge], [.topPath, .bottomPath]]

theorem choices_nodup : choices.Nodup := by decide

theorem mem_choices_iff (b : Batch) : b ∈ choices ↔ batchWellFormed b = true := by
  rcases b with _ | ⟨p, _ | ⟨q, _ | ⟨r, rs⟩⟩⟩
  · decide
  · cases p <;> decide
  · cases p <;> cases q <;> decide
  · simp [choices, batchWellFormed]

/-- A batch cannot use sites already covered by a piece started at an earlier column. -/
def clears (f : Frontier) (b : Batch) : Bool :=
  f.1.separated (batchFootprint b).1 && f.2.separated (batchFootprint b).2.1

/-- Shift the frontier one column after adding the new pieces. -/
def advance (f : Frontier) (b : Batch) : Frontier :=
  (f.2.union (batchFootprint b).2.1, (batchFootprint b).2.2)

def emptyFrontier : Frontier := (.empty, .empty)

/-- Lists of columns, each containing the pieces starting there. The final empty frontier
enforces that every piece fits inside the board. -/
def packings : ℕ → Frontier → List Packing
  | 0, f => if f = emptyFrontier then [[]] else []
  | n + 1, f => (choices.filter (clears f)).flatMap fun b =>
      (packings n (advance f b)).map (b :: ·)

def pieceCount : Packing → ℕ
  | [] => 0
  | b :: bs => b.length + pieceCount bs

noncomputable section

open Polynomial

def packingSeries (n : ℕ) (f : Frontier) : Polynomial ℝ :=
  ((packings n f).map fun p => X ^ pieceCount p).sum

def packingPolynomial (n : ℕ) : Polynomial ℝ :=
  packingSeries n emptyFrontier

private theorem sum_map_const_mul {α : Type*} (xs : List α) (g : α → Polynomial ℝ)
    (a : Polynomial ℝ) : (xs.map fun x => a * g x).sum = a * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem sum_map_flatMap {α β : Type*} (xs : List α) (g : α → List β)
    (h : β → Polynomial ℝ) :
    ((xs.flatMap g).map h).sum = (xs.map fun x => ((g x).map h).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem packingSeries_succ (n : ℕ) (f : Frontier) :
    packingSeries (n + 1) f =
      ((choices.filter (clears f)).map fun b => X ^ b.length *
        packingSeries n (advance f b)).sum := by
  unfold packingSeries
  rw [packings, sum_map_flatMap]
  congr 1
  apply List.map_congr_left
  intro b _
  rw [List.map_map, ← sum_map_const_mul]
  congr 1
  apply List.map_congr_left
  intro p _
  change X ^ (b.length + pieceCount p) = X ^ b.length * X ^ pieceCount p
  exact pow_add _ _ _

def frontierIndex : Frontier → Option (Fin 6)
  | (.empty, .empty) => some 0
  | (.top, .empty) | (.bottom, .empty) => some 1
  | (.top, .top) | (.bottom, .bottom) => some 2
  | (.both, .empty) => some 3
  | (.both, .top) | (.both, .bottom) => some 4
  | (.both, .both) => some 5
  | _ => none

def transferStep (v : Fin 6 → Polynomial ℝ) : Fin 6 → Polynomial ℝ :=
  ![(1 + X) * v 0 + 4 * X * v 1 + 2 * X * v 2 +
        (2 * X + X ^ 2) * v 3 + 2 * X ^ 2 * v 4 + X ^ 2 * v 5,
    v 0 + X * v 1 + X * v 2 + X * v 3,
    v 1 + X * v 3 + X * v 4,
    v 0,
    v 1,
    v 3]

def transferPolynomial : ℕ → Fin 6 → Polynomial ℝ
  | 0 => ![1, 0, 0, 0, 0, 0]
  | n + 1 => transferStep (transferPolynomial n)

private theorem packingSeries_eq_transfer (n : ℕ) (f : Frontier) (i : Fin 6)
    (h : frontierIndex f = some i) : packingSeries n f = transferPolynomial n i := by
  induction n generalizing f i with
  | zero =>
      rcases f with ⟨a, b⟩
      cases a <;> cases b <;> simp [frontierIndex] at h <;> subst i <;>
        simp [packingSeries, packings, emptyFrontier, transferPolynomial, pieceCount]
  | succ n ih =>
      have he := ih (.empty, .empty) 0 rfl
      have ht := ih (.top, .empty) 1 rfl
      have hb := ih (.bottom, .empty) 1 rfl
      have htt := ih (.top, .top) 2 rfl
      have hbb := ih (.bottom, .bottom) 2 rfl
      have hd := ih (.both, .empty) 3 rfl
      have hdt := ih (.both, .top) 4 rfl
      have hdb := ih (.both, .bottom) 4 rfl
      have hdd := ih (.both, .both) 5 rfl
      rw [packingSeries_succ]
      rcases f with ⟨a, b⟩
      cases a <;> cases b <;> simp [frontierIndex] at h <;> subst i <;>
        simp only [choices, List.filter_cons, List.filter_nil, clears, batchFootprint,
          Piece.footprint, Footprint.union, Mask.union, Mask.separated, Bool.and,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.length_cons, List.length_nil, ite_true, ite_false,
          Bool.false_eq_true, advance, transferPolynomial, transferStep,
          Matrix.cons_val] <;>
        simp only [he, ht, hb, htt, hbb, hd, hdt, hdb, hdd] <;> ring

theorem packingPolynomial_eq_transfer (n : ℕ) :
    packingPolynomial n = transferPolynomial n 0 :=
  packingSeries_eq_transfer n emptyFrontier 0 rfl

end

end LadderTwo

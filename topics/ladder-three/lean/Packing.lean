import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Basic

namespace LadderThree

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

/-- A connected set of one, two or three ladder edges, up to horizontal translation.
Distinct edge sets have distinct constructors, even when their occupied vertices agree. -/
inductive Piece
  | vertical0
  | top01
  | bottom01
  | vertical0Top01
  | vertical0Bottom01
  | vertical1Top01
  | vertical1Bottom01
  | top01Top12
  | bottom01Bottom12
  | vertical0Vertical1Top01
  | vertical0Vertical1Bottom01
  | vertical0Top01Bottom01
  | vertical0Top01Top12
  | vertical0Bottom01Bottom12
  | vertical1Top01Bottom01
  | vertical1Top01Top12
  | vertical1Top01Bottom12
  | vertical1Bottom01Top12
  | vertical1Bottom01Bottom12
  | vertical2Top01Top12
  | vertical2Bottom01Bottom12
  | top01Top12Top23
  | bottom01Bottom12Bottom23
  deriving DecidableEq, Repr

def Piece.all : List Piece :=
  [.vertical0, .top01, .bottom01, .vertical0Top01,
  .vertical0Bottom01, .vertical1Top01, .vertical1Bottom01, .top01Top12,
  .bottom01Bottom12, .vertical0Vertical1Top01, .vertical0Vertical1Bottom01, .vertical0Top01Bottom01,
  .vertical0Top01Top12, .vertical0Bottom01Bottom12, .vertical1Top01Bottom01, .vertical1Top01Top12,
  .vertical1Top01Bottom12, .vertical1Bottom01Top12, .vertical1Bottom01Bottom12, .vertical2Top01Top12,
  .vertical2Bottom01Bottom12, .top01Top12Top23, .bottom01Bottom12Bottom23]

instance : Fintype Piece where
  elems := Piece.all.toFinset
  complete x := by cases x <;> decide

abbrev Footprint := Mask × Mask × Mask × Mask
abbrev Frontier := Mask × Mask × Mask
abbrev Batch := List Piece
abbrev Packing := List Batch

def Piece.footprint : Piece → Footprint
  | .vertical0 => (.both, .empty, .empty, .empty)
  | .top01 => (.top, .top, .empty, .empty)
  | .bottom01 => (.bottom, .bottom, .empty, .empty)
  | .vertical0Top01 => (.both, .top, .empty, .empty)
  | .vertical0Bottom01 => (.both, .bottom, .empty, .empty)
  | .vertical1Top01 => (.top, .both, .empty, .empty)
  | .vertical1Bottom01 => (.bottom, .both, .empty, .empty)
  | .top01Top12 => (.top, .top, .top, .empty)
  | .bottom01Bottom12 => (.bottom, .bottom, .bottom, .empty)
  | .vertical0Vertical1Top01 => (.both, .both, .empty, .empty)
  | .vertical0Vertical1Bottom01 => (.both, .both, .empty, .empty)
  | .vertical0Top01Bottom01 => (.both, .both, .empty, .empty)
  | .vertical0Top01Top12 => (.both, .top, .top, .empty)
  | .vertical0Bottom01Bottom12 => (.both, .bottom, .bottom, .empty)
  | .vertical1Top01Bottom01 => (.both, .both, .empty, .empty)
  | .vertical1Top01Top12 => (.top, .both, .top, .empty)
  | .vertical1Top01Bottom12 => (.top, .both, .bottom, .empty)
  | .vertical1Bottom01Top12 => (.bottom, .both, .top, .empty)
  | .vertical1Bottom01Bottom12 => (.bottom, .both, .bottom, .empty)
  | .vertical2Top01Top12 => (.top, .top, .both, .empty)
  | .vertical2Bottom01Bottom12 => (.bottom, .bottom, .both, .empty)
  | .top01Top12Top23 => (.top, .top, .top, .top)
  | .bottom01Bottom12Bottom23 => (.bottom, .bottom, .bottom, .bottom)

def Footprint.union (a b : Footprint) : Footprint :=
  (a.1.union b.1, a.2.1.union b.2.1, a.2.2.1.union b.2.2.1, a.2.2.2.union b.2.2.2)

def Footprint.separated (a b : Footprint) : Bool :=
  a.1.separated b.1 && a.2.1.separated b.2.1 &&
    a.2.2.1.separated b.2.2.1 && a.2.2.2.separated b.2.2.2

def batchFootprint : Batch → Footprint
  | [] => (.empty, .empty, .empty, .empty)
  | p :: ps => p.footprint.union (batchFootprint ps)

/-- There can be at most two pieces at a column. If there are two, the upper one comes first. -/
def batchWellFormed : Batch → Bool
  | [] | [_] => true
  | [p, q] => decide (p.footprint.1 = .top ∧ q.footprint.1 = .bottom) &&
      p.footprint.separated q.footprint
  | _ => false

def choices : List Batch :=
  [[],
   [.vertical0],
   [.top01],
   [.bottom01],
   [.vertical0Top01],
   [.vertical0Bottom01],
   [.vertical1Top01],
   [.vertical1Bottom01],
   [.top01Top12],
   [.bottom01Bottom12],
   [.vertical0Vertical1Top01],
   [.vertical0Vertical1Bottom01],
   [.vertical0Top01Bottom01],
   [.vertical0Top01Top12],
   [.vertical0Bottom01Bottom12],
   [.vertical1Top01Bottom01],
   [.vertical1Top01Top12],
   [.vertical1Top01Bottom12],
   [.vertical1Bottom01Top12],
   [.vertical1Bottom01Bottom12],
   [.vertical2Top01Top12],
   [.vertical2Bottom01Bottom12],
   [.top01Top12Top23],
   [.bottom01Bottom12Bottom23],
   [.top01, .bottom01],
   [.top01, .bottom01Bottom12],
   [.top01, .vertical2Bottom01Bottom12],
   [.top01, .bottom01Bottom12Bottom23],
   [.top01Top12, .bottom01],
   [.top01Top12, .bottom01Bottom12],
   [.top01Top12, .bottom01Bottom12Bottom23],
   [.vertical2Top01Top12, .bottom01],
   [.top01Top12Top23, .bottom01],
   [.top01Top12Top23, .bottom01Bottom12],
   [.top01Top12Top23, .bottom01Bottom12Bottom23]]

theorem choices_nodup : choices.Nodup := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem mem_choices_single :
    ∀ p : Piece, [p] ∈ choices ↔ batchWellFormed [p] = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem mem_choices_pair :
    ∀ p q : Piece, [p, q] ∈ choices ↔ batchWellFormed [p, q] = true := by decide

theorem mem_choices_iff (b : Batch) : b ∈ choices ↔ batchWellFormed b = true := by
  rcases b with _ | ⟨p, _ | ⟨q, _ | ⟨r, rs⟩⟩⟩
  · decide
  · exact mem_choices_single p
  · exact mem_choices_pair p q
  · simp [choices, batchWellFormed]

/-- A batch cannot use sites already covered by a piece started at an earlier column. -/
def clears (f : Frontier) (b : Batch) : Bool :=
  f.1.separated (batchFootprint b).1 && f.2.1.separated (batchFootprint b).2.1 &&
    f.2.2.separated (batchFootprint b).2.2.1

/-- Shift the frontier one column after adding the new pieces. -/
def advance (f : Frontier) (b : Batch) : Frontier :=
  (f.2.1.union (batchFootprint b).2.1, f.2.2.union (batchFootprint b).2.2.1,
    (batchFootprint b).2.2.2)

def emptyFrontier : Frontier := (.empty, .empty, .empty)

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

/-- Reachable frontiers, identifying row swaps and the two states with identical continuation. -/
def frontierIndex : Frontier → Option (Fin 10)
  | (.empty, .empty, .empty) => some 0
  | (.top, .empty, .empty) | (.bottom, .empty, .empty) => some 1
  | (.both, .empty, .empty) => some 2
  | (.top, .top, .empty) | (.bottom, .bottom, .empty) => some 3
  | (.both, .top, .empty) | (.both, .bottom, .empty) => some 4
  | (.top, .both, .empty) | (.bottom, .both, .empty) => some 5
  | (.top, .top, .top) | (.bottom, .bottom, .bottom) => some 6
  | (.both, .both, .empty) => some 5
  | (.both, .top, .top) | (.both, .bottom, .bottom) => some 7
  | (.both, .both, .top) | (.both, .both, .bottom) => some 8
  | (.both, .both, .both) => some 9
  | _ => none

def transferStep (v : Fin 10 → Polynomial ℝ) : Fin 10 → Polynomial ℝ :=
  ![(1 + X) * v 0 + 4 * X * v 1 + (6 * X + X ^ 2) * v 2 + 4 * X * v 3 + (4 * X + 2 * X ^ 2) * v 4 + (2 * X + 3 * X ^ 2) * v 5 + 2 * X * v 6 + 2 * X ^ 2 * v 7 + 2 * X ^ 2 * v 8 + X ^ 2 * v 9,
    v 0 + X * v 1 + X * v 2 + X * v 3 + 2 * X * v 4 + X * v 5 + X * v 6,
    v 0,
    v 1 + X * v 2 + X * v 4 + X * v 5 + X * v 7,
    v 1,
    v 2,
    v 3 + X * v 4 + X * v 5 + X * v 8,
    v 3,
    v 4,
    v 5]

def transferPolynomial : ℕ → Fin 10 → Polynomial ℝ
  | 0 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | n + 1 => transferStep (transferPolynomial n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem packingSeries_eq_transfer (n : ℕ) (f : Frontier) (i : Fin 10)
    (h : frontierIndex f = some i) : packingSeries n f = transferPolynomial n i := by
  induction n generalizing f i with
  | zero =>
      rcases f with ⟨a, b, c⟩
      cases a <;> cases b <;> cases c <;> simp [frontierIndex] at h <;> subst i <;>
        simp [packingSeries, packings, emptyFrontier, transferPolynomial, pieceCount]
  | succ n ih =>
      have h0 := ih (.empty, .empty, .empty) 0 rfl
      have h1 := ih (.top, .empty, .empty) 1 rfl
      have h2 := ih (.bottom, .empty, .empty) 1 rfl
      have h3 := ih (.both, .empty, .empty) 2 rfl
      have h5 := ih (.top, .top, .empty) 3 rfl
      have h10 := ih (.bottom, .bottom, .empty) 3 rfl
      have h7 := ih (.both, .top, .empty) 4 rfl
      have h11 := ih (.both, .bottom, .empty) 4 rfl
      have h13 := ih (.top, .both, .empty) 5 rfl
      have h14 := ih (.bottom, .both, .empty) 5 rfl
      have h21 := ih (.top, .top, .top) 6 rfl
      have h42 := ih (.bottom, .bottom, .bottom) 6 rfl
      have h15 := ih (.both, .both, .empty) 5 rfl
      have h23 := ih (.both, .top, .top) 7 rfl
      have h43 := ih (.both, .bottom, .bottom) 7 rfl
      have h31 := ih (.both, .both, .top) 8 rfl
      have h47 := ih (.both, .both, .bottom) 8 rfl
      have h63 := ih (.both, .both, .both) 9 rfl
      rw [packingSeries_succ]
      rcases f with ⟨a, b, c⟩
      cases a <;> cases b <;> cases c <;> simp [frontierIndex] at h <;> subst i <;>
        simp only [choices, List.filter_cons, List.filter_nil, clears, batchFootprint,
          Piece.footprint, Footprint.union, Mask.union, Mask.separated, Bool.and,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.length_cons, List.length_nil, ite_true, ite_false,
          Bool.false_eq_true, advance, transferPolynomial, transferStep,
          Matrix.cons_val] <;>
        simp only [h0, h1, h2, h3, h5, h10, h7, h11, h13, h14, h21, h42, h15, h23, h43, h31, h47, h63] <;> ring

theorem packingPolynomial_eq_transfer (n : ℕ) :
    packingPolynomial n = transferPolynomial n 0 :=
  packingSeries_eq_transfer n emptyFrontier 0 rfl

end

end LadderThree

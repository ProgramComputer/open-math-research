import FiveData
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Five
open Polynomial
open scoped BigOperators
open Ladder
noncomputable section

set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def F (x : ℝ) (n : ℕ) : ℝ := (Six.poly 5 n).eval (-x)

def lag (x : ℝ) (i : Fin 21) : ℝ := ev x (lagCoeffs i)

def row (x : ℝ) (n : ℕ) (i : Fin 26) : ℝ :=
  (Six.future 5 n (state i)).eval (-x)

structure Represented (x : ℝ) (f : Six.State → Six.Poly) (v : Fin 26 → ℝ) : Prop where
  canonical : ∀ i, (f (state i)).eval (-x) = v i
  flipped : ∀ i, (f (state i).flip).eval (-x) = v i

theorem sum26 (f : Fin 26 → ℝ) : (∑ i, f i) =
    f 25 + f 24 + f 23 + f 22 + f 21 + f 20 + f 19 + f 18 + f 17 + f 16 + f 15 + f 14 + f 13 + f 12 + f 11 + f 10 + f 9 + f 8 + f 7 + f 6 + f 5 + f 4 + f 3 + f 2 + f 1 + f 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (f 24 + (f 25 + 0)))))))))))))))))))))))))) = _
  ring

private def sparse (x : ℝ) (v : Fin 26 → ℝ) (i : Fin 26) : ℝ :=
  match i.val with
  | 0 => ev x [1] * v 5 + ev x [1] * v 4 + ev x [2] * v 3 + ev x [2] * v 2 + ev x [1] * v 1 + ev x [1] * v 0
  | 1 => ev x [1] * v 7 + ev x [2] * v 6 + ev x [3] * v 5 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0
  | 2 => ev x [1] * v 8 + ev x [1] * v 7 + ev x [1] * v 6 + ev x [1] * v 5 + ev x [0, -1] * v 3 + ev x [0, -1] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0
  | 3 => ev x [1] * v 10 + ev x [2] * v 9 + ev x [3] * v 7 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0
  | 4 => ev x [1] * v 11 + ev x [1] * v 10 + ev x [0, -2] * v 6 + ev x [0, -2] * v 5 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 5 => ev x [2] * v 12 + ev x [3] * v 10 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0
  | 6 => ev x [1] * v 13 + ev x [1] * v 10 + ev x [1] * v 9 + ev x [1] * v 7 + ev x [0, -1] * v 3 + ev x [0, -1] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0
  | 7 => ev x [2] * v 14 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0
  | 8 => ev x [1] * v 15 + ev x [0, -1] * v 9 + ev x [0, -1] * v 7 + ev x [0, -1] * v 6 + ev x [0, -1] * v 5 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 9 => ev x [1] * v 16 + ev x [1] * v 12 + ev x [1] * v 10 + ev x [0, -1] * v 3 + ev x [0, -1] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0
  | 10 => ev x [0, -1] * v 1 + ev x [0, -1] * v 0
  | 11 => ev x [1] * v 17 + ev x [0, -2] * v 9 + ev x [0, -2] * v 7 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 12 => ev x [1] * v 18 + ev x [1] * v 14 + ev x [0, -1] * v 3 + ev x [0, -1] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0
  | 13 => ev x [1] * v 19 + ev x [0, -1] * v 12 + ev x [0, -1] * v 10 + ev x [0, -1] * v 6 + ev x [0, -1] * v 5 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 14 => ev x [0, -1] * v 3 + ev x [0, -1] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0
  | 15 => ev x [1] * v 20 + ev x [0, -1] * v 12 + ev x [0, -1] * v 10 + ev x [0, -1] * v 9 + ev x [0, -1] * v 7 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 16 => ev x [1] * v 21 + ev x [0, -1] * v 14 + ev x [0, -1] * v 6 + ev x [0, -1] * v 5 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 17 => ev x [1] * v 22 + ev x [0, -2] * v 12 + ev x [0, -2] * v 10 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 18 => ev x [0, -1] * v 6 + ev x [0, -1] * v 5 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 19 => ev x [1] * v 23 + ev x [0, -1] * v 14 + ev x [0, -1] * v 9 + ev x [0, -1] * v 7 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 20 => ev x [1] * v 24 + ev x [0, -1] * v 14 + ev x [0, -1] * v 12 + ev x [0, -1] * v 10 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 21 => ev x [0, -1] * v 9 + ev x [0, -1] * v 7 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 22 => ev x [1] * v 25 + ev x [0, -2] * v 14 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 23 => ev x [0, -1] * v 12 + ev x [0, -1] * v 10 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 24 => ev x [0, -1] * v 14 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | 25 => ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0
  | _ => 0

private theorem sparse_eq (x : ℝ) (v : Fin 26 → ℝ) (i : Fin 26) :
    (∑ j, ev x (T i j) * v j) = sparse x v i := by
  rw [sum26]
  fin_cases i
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [1] * v 5 + ev x [1] * v 4 + ev x [2] * v 3 + ev x [2] * v 2 + ev x [1] * v 1 + ev x [1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [1] * v 7 + ev x [2] * v 6 + ev x [3] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [1] * v 8 + ev x [1] * v 7 + ev x [1] * v 6 + ev x [1] * v 5 + ev x [] * v 4 + ev x [0, -1] * v 3 + ev x [0, -1] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [1] * v 10 + ev x [2] * v 9 + ev x [] * v 8 + ev x [3] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [1] * v 11 + ev x [1] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [0, -2] * v 6 + ev x [0, -2] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [2] * v 12 + ev x [] * v 11 + ev x [3] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [1] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [1] * v 10 + ev x [1] * v 9 + ev x [] * v 8 + ev x [1] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [0, -1] * v 3 + ev x [0, -1] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [2] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [1] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [0, -1] * v 9 + ev x [] * v 8 + ev x [0, -1] * v 7 + ev x [0, -1] * v 6 + ev x [0, -1] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [1] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [1] * v 12 + ev x [] * v 11 + ev x [1] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [0, -1] * v 3 + ev x [0, -1] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [1] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [0, -2] * v 9 + ev x [] * v 8 + ev x [0, -2] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [1] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [1] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [0, -1] * v 3 + ev x [0, -1] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [1] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [0, -1] * v 12 + ev x [] * v 11 + ev x [0, -1] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [0, -1] * v 6 + ev x [0, -1] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [0, -1] * v 3 + ev x [0, -1] * v 2 + ev x [0, -1] * v 1 + ev x [0, -1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [1] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [0, -1] * v 12 + ev x [] * v 11 + ev x [0, -1] * v 10 + ev x [0, -1] * v 9 + ev x [] * v 8 + ev x [0, -1] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [1] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [0, -1] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [0, -1] * v 6 + ev x [0, -1] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [1] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [0, -2] * v 12 + ev x [] * v 11 + ev x [0, -2] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [0, -1] * v 6 + ev x [0, -1] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [1] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [0, -1] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [0, -1] * v 9 + ev x [] * v 8 + ev x [0, -1] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [1] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [0, -1] * v 14 + ev x [] * v 13 + ev x [0, -1] * v 12 + ev x [] * v 11 + ev x [0, -1] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [0, -1] * v 9 + ev x [] * v 8 + ev x [0, -1] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [1] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [0, -2] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [0, -1] * v 12 + ev x [] * v 11 + ev x [0, -1] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [0, -1] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]
  · change ev x [] * v 25 + ev x [] * v 24 + ev x [] * v 23 + ev x [] * v 22 + ev x [] * v 21 + ev x [] * v 20 + ev x [] * v 19 + ev x [] * v 18 + ev x [] * v 17 + ev x [] * v 16 + ev x [] * v 15 + ev x [] * v 14 + ev x [] * v 13 + ev x [] * v 12 + ev x [] * v 11 + ev x [] * v 10 + ev x [] * v 9 + ev x [] * v 8 + ev x [] * v 7 + ev x [] * v 6 + ev x [] * v 5 + ev x [] * v 4 + ev x [] * v 3 + ev x [] * v 2 + ev x [0, 0, 1] * v 1 + ev x [0, 0, 1] * v 0 = _
    simp [sparse, ev]

set_option maxHeartbeats 12000000 in
private theorem step (x : ℝ) (f : Six.State → Six.Poly) (v : Fin 26 → ℝ)
    (h : Represented x f v) :
    Represented x (Six.transfer 5 f) (fun i => ∑ j, ev x (T i j) * v j) := by
  obtain ⟨hc, hf⟩ := h
  -- Each displayed transfer row is checked against both orientations of the state.
  have hc0 := hc 0
  have hf0 := hf 0
  have hc1 := hc 1
  have hf1 := hf 1
  have hc2 := hc 2
  have hf2 := hf 2
  have hc3 := hc 3
  have hf3 := hf 3
  have hc4 := hc 4
  have hf4 := hf 4
  have hc5 := hc 5
  have hf5 := hf 5
  have hc6 := hc 6
  have hf6 := hf 6
  have hc7 := hc 7
  have hf7 := hf 7
  have hc8 := hc 8
  have hf8 := hf 8
  have hc9 := hc 9
  have hf9 := hf 9
  have hc10 := hc 10
  have hf10 := hf 10
  have hc11 := hc 11
  have hf11 := hf 11
  have hc12 := hc 12
  have hf12 := hf 12
  have hc13 := hc 13
  have hf13 := hf 13
  have hc14 := hc 14
  have hf14 := hf 14
  have hc15 := hc 15
  have hf15 := hf 15
  have hc16 := hc 16
  have hf16 := hf 16
  have hc17 := hc 17
  have hf17 := hf 17
  have hc18 := hc 18
  have hf18 := hf 18
  have hc19 := hc 19
  have hf19 := hf 19
  have hc20 := hc 20
  have hf20 := hf 20
  have hc21 := hc 21
  have hf21 := hf 21
  have hc22 := hc 22
  have hf22 := hf 22
  have hc23 := hc 23
  have hf23 := hf 23
  have hc24 := hc 24
  have hf24 := hf 24
  have hc25 := hc 25
  have hf25 := hf 25
  simp [state, Six.State.flip] at  hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 hc22 hc23 hc24 hc25 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 hf23 hf24 hf25
  constructor <;> intro i <;> fin_cases i <;>
    rw [sparse_eq] <;>
    norm_num [sparse, state, Six.State.flip, Six.State.slide, Six.State.link,
      Six.State.cap, Six.transfer, Six.bridge, Six.move, Six.accept, ev, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hf18, hf19, hf20, hf21, hf22, hf23, hf24, hf25] <;> ring

private theorem represented_row (x : ℝ) (n : ℕ) :
    Represented x (Six.future 5 n) (row x n) := by
  induction n with
  | zero =>
    constructor
    · intro i
      rfl
    · intro i
      fin_cases i <;> simp [row, Six.future, state, Six.State.finish, Six.State.flip]
  | succ n ih =>
    have hs := step x _ _ ih
    exact ⟨fun _ => rfl, fun i => (hs.flipped i).trans (hs.canonical i).symm⟩

theorem row_zero (x : ℝ) (i : Fin 26) : row x 0 i = ev x (finish i) := by
  fin_cases i <;> norm_num [row, Six.future, state, Six.State.finish, finish, ev] <;> ring

theorem row_succ (x : ℝ) (n : ℕ) (i : Fin 26) :
    row x (n+1) i = ∑ j, ev x (T i j) * row x n j :=
  (step x _ _ (represented_row x n)).canonical i

theorem F_zero (x : ℝ) : F x 0 = 1 := by
  simp [F, Six.poly_output, Six.output]

theorem F_succ (x : ℝ) (n : ℕ) : F x (n+1) = row x n 0 + row x n 1 := by
  simp [F, Six.poly_output, Six.output, Six.bridge, Six.accept, Six.State.cap,
    Six.State.link, row, state]

end
end Five

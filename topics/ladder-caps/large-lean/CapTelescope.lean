import CapPotential
noncomputable section
namespace CapSum
open LadderMark Polynomial

abbrev row (n : ℕ) (s : Stage) := rowU (-1 : ℝ) n s
abbrev out (n : ℕ) := markedU (-1 : ℝ) n

def dot {R : Type*} [CommRing R] (f g : Stage → R) : R :=
  (stages.map fun s => f s * g s).sum

private theorem swap {R α β : Type*} [AddCommMonoid R] (xs : List α) (ys : List β)
    (f : α → β → R) :
    (xs.map fun a => (ys.map (f a)).sum).sum =
      (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  induction xs with
  | nil => induction ys <;> simp_all
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons, ih, List.sum_map_add]

theorem advance (n : ℕ) (s : Stage) :
    row (n+1) s = dot (row n) (fun d => edge X (stepWeights d s)) := by
  simp only [row,rowU,dot,edge]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  simp only [map_pow,map_neg,map_one]
  ring

theorem initial_row (s : Stage) : row 0 s = edge X (startWeights s) := by
  simp [row,rowU,edge]

theorem terminal_row (n : ℕ) : out n = dot (row n) (fun d => edge X (finishWeights d)) := by
  unfold out markedU dot edge
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  simp only [map_pow,map_neg,map_one]
  ring

def Z (n : ℕ) : ℝ[X] := dot (row n) (potential X)

theorem Z_zero : Z 0 = initialPotential X := by simp [Z,dot,initial_row,initialPotential]


private theorem transpose {R : Type*} [CommRing R] (a : Stage → Stage → R)
    (r v : Stage → R) :
    dot (fun d => dot r (fun s => a s d)) v = dot r (fun s => dot (a s) v) := by
  unfold dot
  simp only [← List.sum_map_mul_right, ← List.sum_map_mul_left, mul_assoc]
  apply swap

private theorem dot_add {R : Type*} [CommRing R] (r a b : Stage → R) :
    dot r (fun s => a s + b s) = dot r a + dot r b := by
  simp only [dot, mul_add, List.sum_map_add]

private theorem dot_scale {R : Type*} [CommRing R] (c : R) (r a : Stage → R) :
    dot r (fun s => c * a s) = c * dot r a := by
  unfold dot
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  ring

theorem Z_step (n : ℕ) :
    23 * Z n = Z (n+1) + (resolventScale : ℝ[X]) * MarkedAggregate.den X * out n := by
  let A (s d : Stage) := edge (X:ℝ[X]) (stepWeights s d)
  let K := (resolventScale : ℝ[X]) * MarkedAggregate.den X
  have he : ∀ s, 23 * potential (X:ℝ[X]) s =
      dot (A s) (potential X) + K * edge X (finishWeights s) := potential_step X
  have hrow : row (n+1) = fun d => dot (row n) (fun s => A s d) := funext (advance n)
  simp only [Z, terminal_row, hrow]
  rw [← dot_scale, transpose]
  change dot (row n) (fun s => 23 * potential X s) =
    dot (row n) (fun s => dot (A s) (potential X)) +
    K * dot (row n) (fun d => edge X (finishWeights d))
  simp only [he, dot_add, dot_scale]

#print axioms Z_step
end CapSum

import LegendreData

noncomputable section
namespace CellAverage

def tensorRow (f g : RowFn) : Poly := fun w => f (fun i => g (fun j => w i j))
def rowUnit : RowFn := fun w => w 0
def rowVar : RowFn := fun w => w 1

/-- Reproducing row on the parity of j for the tilted measure. -/
def endKernel (j : ℕ) (h : ℝ) : RowFn :=
  fun w => (1/(1-h*capacity j)) * legD j w

/-- Replacing the x kernel adds only the latest parity layer. -/
def rowsTo (n : ℕ) (c d : ℝ) : ℕ → Poly
  | 0 => tensorRow (endKernel 0 c) (endKernel n d)
  | i+1 => fun w => rowsTo n c d i w +
      tensorRow (endKernel (2*(i+1)) c) (endKernel (n-2*(i+1)) d) w -
      tensorRow (endKernel (2*i) c) (endKernel (n-2*(i+1)) d) w

def cornerKernel (n : ℕ) (c d : ℝ) := rowsTo n c d (n/2)

def oddAux (n : ℕ) (c d : ℝ) : Poly :=
  let R := cornerKernel n c d
  fun w => (1-c*d*val R 1 1) * rowYPoly (tilted (n+1) d) w +
    c*d * R (fun i j => w i (j+1))

def evenAux (n : ℕ) (c d e : ℝ) : Poly := fun w =>
  rowYPoly (tilted (n+1) d) w -
  (1-e) * tensorRow (tilted n c) rowVar w -
  e * tensorRow (tilted (n-2) c) (tilted 3 d) w

def aux (n : ℕ) (c d e : ℝ) : Poly :=
  if n%2 = 0 then evenAux n c d e else oddAux n c d

def KernelRange (n : ℕ) (c d : ℝ) : Prop :=
  (∀ j < n, c * capacity j < 1) ∧ (∀ j ≤ n, d * capacity j < 1)

def AuxTest : Prop :=
  ∀ (n : ℕ) (u a e : ℝ), 2 ≤ n →
    let c := (1+u)*a
    let d := (1-u)*a
    KernelRange n c d → Degree (n+1) (aux n c d e) ∧
      ∀ f : Poly, Degree (n-1) f → residual u a (product (aux n c d e) f) = 0

end CellAverage

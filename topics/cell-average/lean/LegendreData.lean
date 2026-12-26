import RowStartTest

noncomputable section
namespace CellAverage

/-- Apply X + (X²-1) d/dX divided on the derivative term by n+1. -/
def raiseTerm (n : ℕ) (w : ℕ → ℝ) (j : ℕ) :=
  w (j+1) + (j:ℝ)/((n:ℝ)+1)*(w (j+1) - w (j-1))

def legendre : ℕ → RowFn
  | 0 => fun w => w 0
  | n+1 => fun w => legendre n (raiseTerm n w)

def legD (n : ℕ) : RowFn :=
  fun w => legendre (n+1) (fun i => (i:ℝ)*w (i-1))

def capacity (n : ℕ) := ((n:ℝ)+1)*((n:ℝ)+2)/2

/-- The row normalized to 1 at the right endpoint and orthogonal
for the uniform mean minus h times the endpoint mean. -/
def tilted (n : ℕ) (h : ℝ) : RowFn :=
  fun w => (1-h*capacity n)*legendre n w + h*legD n w

def scaledMoment (h : ℝ) (i : ℕ) := moment i - h * endPt i

def LegendreTest : Prop :=
  ∀ (n : ℕ) (h : ℝ), RowDegree n (tilted n h) ∧
    (∀ i, tilted n h (fun j => endPt (j+i)) = endPt (n+i)) ∧
    (∀ i < n, tilted n h (fun j => scaledMoment h (j+i)) = 0)

end CellAverage

import SidesTest

/-! A rational correction to the line joining the endpoints of a
telescoping sum. Both parities use the same denominators. -/
noncomputable section
namespace CellAverage

def vC (x y : ℝ) := (x+1)*(y+1)

def vEven (x y : ℝ) :=
  -3542 - 1290*y + 6402*x + 2295*y^2 - 4486*x*y - 345*x^2 +
    120*y^3 + 2124*x*y^2 + 579*x^2*y - 50*x^3

def vOdd (x y : ℝ) :=
  9 - 16*y + 24*x + 38*y^2 + 7*x*y + x^2 +
    y^3 + 16*x*y^2 + 6*x^2*y - x^3

/-- Here h=m-1 and x+y=h. -/
def vH (k : ℝ) (s : ℝ → ℝ → ℝ) (h x y : ℝ) :=
  x/h + x*y*s x y/(k*h^3*vC x y)

/-- The correction uses adjacent pairs (i,j-1) and (i-1,j).
The product of the positive denominators clears the comparison. -/
def vDiff (k : ℝ) (s : ℝ → ℝ → ℝ) (h i j P Q : ℝ) :=
  k*(Q-h*P)*h^2*vC (i-1) j*vC i (j-1) +
    Q*(i*(j-1)*s i (j-1)*vC (i-1) j - (i-1)*j*s (i-1) j*vC i (j-1))

def vEN (m i j : ℝ) := (m+1)*(2*m+1)*(4*i+1)*(2*j+1)
def vED (m i j : ℝ) := i*j*(4*(m+i+1)^2-1)*(2*(m+j)+3)
def vON (m i j : ℝ) := m*(2*m+1)*(4*i-1)*(2*j+1)
def vOD (m i j : ℝ) := (2*i-1)*j*(4*(m+i)^2-1)*(m+j+1)

end CellAverage

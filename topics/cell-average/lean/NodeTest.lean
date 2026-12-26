import CellPoly
import OpenTest
import Mathlib.Data.Finset.Sum

/-! Data for checking the common intersections in the total-degree
construction. All assumptions on the input are collected in this file.
See also the independent target statement in OriginalOCAD. -/

noncomputable section
namespace CellAverage
open Finset

def scan (k : ℕ) (v : ℕ → ℝ) : Table :=
  fun i j => if i+j=k then v i else 0

def shiftTop (p : Poly) (k : ℕ) (m : ℕ) (v : ℕ → ℝ) : ℝ :=
  p (scan k (fun i => v (i+m)))

def positions (n : ℕ) := (range (n+1)).disjSum (range n)
def topRows (q b : Poly) (n : ℕ) : ℕ ⊕ ℕ → (ℕ → ℝ) → ℝ :=
  Sum.elim (shiftTop q n) (shiftTop b (n+1))

/-- Injectivity of the Sylvester matrix of the top homogeneous parts.
The two shift lengths are n+1 and n. -/
def RegularTop (n : ℕ) (q b : Poly) : Prop :=
  ∀ a : ℕ ⊕ ℕ → ℝ,
    (∀ v, ∑ j ∈ positions n, a j * topRows q b n j v = 0) → ∀ j ∈ positions n, a j = 0

/-- Pair the coefficients of the divided difference of X^i at s
with an arbitrary table of values on powers of X. -/
def difference (s : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => u i + s * difference s u i

def dx (s : ℝ) (p : Poly) : Poly :=
  fun w => p (fun i j => difference s (fun h => w h j) i)

def dy (s r : ℝ) (p : Poly) : Poly :=
  fun w => p (fun i j => s^i * difference r (fun h => w 0 h) j)

def partialX (p : Poly) (s r : ℝ) :=
  p (fun i j => (i:ℝ) * s^(i-1)*r^j)

def partialY (p : Poly) (s r : ℝ) :=
  p (fun i j => s^i * ((j:ℝ) * r^(j-1)))

def detPoly (q b : Poly) (s r : ℝ) : Poly := fun w =>
  product (dx s q) (dy s r b) w - product (dx s b) (dy s r q) w

def jac (q b : Poly) (s r : ℝ) :=
  partialX q s r * partialY b s r - partialX b s r * partialY q s r

/-- Input to the intersection test. A rank test on the two
leading forms is an explicit hypothesis in addition to the moment
conditions and the geometric and sign tests at the nodes. -/
structure Intersection (n : ℕ) (u a : ℝ) where
  q : Poly
  b : Poly
  x : ℕ → ℝ
  y : ℕ → ℝ
  positive : 0 < n
  degreeQ : Degree n q
  degreeB : Degree (n+1) b
  corner : val q 1 1 = 1
  annQ : ∀ p, Degree n p → residual u a (product q p) = 0
  annB : ∀ p, Degree (n-1) p → residual u a (product b p) = 0
  regular : RegularTop n q b
  distinct : ∀ i < n*(n+1), ∀ j < n*(n+1), i ≠ j → x j ≠ x i ∨ y j ≠ y i
  xCell : ∀ i < n*(n+1), |x i| ≤ 1
  yCell : ∀ i < n*(n+1), |y i| ≤ 1
  zerosQ : ∀ i < n*(n+1), val q (x i) (y i) = 0
  zerosB : ∀ i < n*(n+1), val b (x i) (y i) = 0
  simple : ∀ i < n*(n+1), jac q b (x i) (y i) ≠ 0
  sign : ∀ i < n*(n+1), 0 ≤ residual u a (detPoly q b (x i) (y i)) / jac q b (x i) (y i)

/-- Conditional reduction at one fixed total degree. For each positive
unequal weight one must supply the whole intersection certificate. -/
def IntersectionTest : Prop :=
  ∀ k : ℕ, (∀ u : ℝ, 0 < u → u < 1 → ∃ a, Nonempty (Intersection (k/2) u a)) →
  ∀ θ : ℝ, -1 ≤ θ → θ ≤ 1 → OriginalOCAD.AtDegree k θ

end CellAverage

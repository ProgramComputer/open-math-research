import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Cui, Ding and Wu, arXiv:2212.05045v1, Conjecture 3.2, printed p. 20.
The outstanding space is the ordinary total-degree space. We represent
a polynomial by the functional which pairs its coefficients with an
arbitrary table of monomial values. For example, evaluating at (x,y)
uses the table x^i y^j. A table supported at one index recovers that
coefficient.
-/

noncomputable section
namespace CellAverage

abbrev Table := ℕ → ℕ → ℝ
abbrev Poly := Table → ℝ

/-- Finite sums of monomials with real coefficients and total degree at most k. -/
inductive Degree (k : ℕ) : Poly → Prop
  | zero : Degree k (fun _ => 0)
  | step {p : Poly} (i j : ℕ) (a : ℝ) (d : i + j ≤ k) (hp : Degree k p) :
      Degree k (fun w => a * w i j + p w)

def val (p : Poly) (x y : ℝ) := p (fun i j => x ^ i * y ^ j)

def square (p : Poly) : Poly :=
  fun w => p (fun i j => p (fun r s => w (i + r) (j + s)))

/-- Average over the two endpoints of [-1,1]. -/
def endPt (i : ℕ) : ℝ := if i % 2 = 0 then 1 else 0

/-- Probability integral of x^i over [-1,1]. -/
def moment (i : ℕ) : ℝ := endPt i / (i + 1 : ℝ)

def area (p : Poly) := p (fun i j => moment i * moment j)
def edgeX (p : Poly) := p (fun i j => endPt i * moment j)
def edgeY (p : Poly) := p (fun i j => moment i * endPt j)
def boundary (θ : ℝ) (p : Poly) := (1 + θ) * edgeX p + (1 - θ) * edgeY p

def Nonnegative (p : Poly) : Prop :=
  ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → 0 ≤ val p x y

/-- The real values of the quotient. A zero denominator contributes
infinity in the original definition. It does not enter this set.
The constant polynomial one has quotient one half. -/
def ratios (θ : ℝ) (S : Poly → Prop) : Set ℝ :=
  {a | ∃ p, S p ∧ boundary θ p ≠ 0 ∧ a = area p / boundary θ p}

def positive (k : ℕ) (p : Poly) : Prop := Degree k p ∧ Nonnegative p
def squares (k : ℕ) (p : Poly) : Prop := ∃ q, Degree (k / 2) q ∧ p = square q

def Claim (k : ℕ) (θ : ℝ) : Prop :=
  sInf (ratios θ (positive k)) = sInf (ratios θ (squares k)) ∧
  ∃ q, Degree (k / 2) q ∧ (∃ x y, val q x y ≠ 0) ∧
    positive k (square q) ∧ boundary θ (square q) ≠ 0 ∧
    area (square q) / boundary θ (square q) = sInf (ratios θ (positive k))

def TotalDegreeQuestion : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ θ : ℝ, -1 ≤ θ → θ ≤ 1 → Claim k θ

end CellAverage

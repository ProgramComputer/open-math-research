import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Independent statement of the total degree part of Conjecture 3.2 in Shumo Cui,
Shengrong Ding and Kailiang Wu, arXiv:2212.05045v1, §3.7, printed p. 20.
The reference cell is the closed square from §3.3. The edge means are from
(3.20), the extended quotient from Lemma 3.20 and criticality from (3.47).
-/
namespace OriginalOCAD

noncomputable section

/-- A list denotes a sum. Repeated exponent pairs are permitted. -/
structure Term where
  c : ℝ
  i : ℕ
  j : ℕ

abbrev Poly := List Term

def Bounded (k : ℕ) (p : Poly) : Prop :=
  ∀ t ∈ p, t.i + t.j ≤ k

def eval (p : Poly) (x y : ℝ) : ℝ :=
  (p.map fun t => t.c * x ^ t.i * y ^ t.j).sum

def Admissible (k : ℕ) (p : Poly) : Prop :=
  Bounded k p ∧ ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → 0 ≤ eval p x y

def square (q : Poly) : Poly :=
  q.flatMap fun s => q.map fun t => ⟨s.c * t.c, s.i + t.i, s.j + t.j⟩

/-- The mean of the nth power over [-1,1], by its polynomial antiderivative. -/
def mean (n : ℕ) : ℝ := (1 - (-1 : ℝ) ^ (n+1)) / (2 * ((n : ℝ) + 1))

def cell (p : Poly) : ℝ :=
  (p.map fun t => t.c * mean t.i * mean t.j).sum

/-- Mean on the vertical edge at x = a. -/
def vertical (p : Poly) (a : ℝ) : ℝ :=
  (p.map fun t => t.c * a ^ t.i * mean t.j).sum

/-- Mean on the horizontal edge at y = b. -/
def horizontal (p : Poly) (b : ℝ) : ℝ :=
  (p.map fun t => t.c * mean t.i * b ^ t.j).sum

def weight (θ : ℝ) (p : Poly) : ℝ :=
  (1 + θ) * ((vertical p (-1) + vertical p 1) / 2) +
  (1 - θ) * ((horizontal p (-1) + horizontal p 1) / 2)

open Classical in
def phi (θ : ℝ) (p : Poly) : WithTop ℝ :=
  if weight θ p = 0 then ⊤ else ↑(cell p / weight θ p)

def positiveValues (k : ℕ) (θ : ℝ) : Set (WithTop ℝ) :=
  {v | ∃ p : Poly, Admissible k p ∧ phi θ p = v}

def squareValues (k : ℕ) (θ : ℝ) : Set (WithTop ℝ) :=
  {v | ∃ q : Poly, Bounded (k/2) q ∧ phi θ (square q) = v}

/-- Both greatest lower bounds have the same value, attained by a nonzero square.
The constant 1 has quotient 1/2, so the common minimum must be finite. -/
def AtDegree (k : ℕ) (θ : ℝ) : Prop :=
  ∃ q : Poly, Bounded (k/2) q ∧ (∃ x y, eval q x y ≠ 0) ∧
    Admissible k (square q) ∧
    ∃ r : ℝ, phi θ (square q) = ↑r ∧
      IsGLB (positiveValues k θ) (↑r) ∧ IsGLB (squareValues k θ) (↑r)

def Conjecture32P : Prop :=
  ∀ k : ℕ, 0 < k → ∀ θ : ℝ, -1 ≤ θ → θ ≤ 1 → AtDegree k θ

end
end OriginalOCAD

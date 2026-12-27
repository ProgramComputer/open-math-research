import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
The line-network question of Aveklouris, Vlasiou and Zwart,
*A Fluid Model of an Electric Vehicle Charging Network*, arXiv:2004.05637v1,
Definition 6.1 and following paragraph, p. 12.

This statement specializes equations (2.1)–(2.6) to one vehicle class on
the path 0–1–2–3. Bus 0 is the feeder. Resistance and reactance both equal
one on each line. A single utility function applies at all three stations.
An example in this subclass suffices to disprove the universal claim.
-/

noncomputable section

namespace EV

/-- Two-sided derivative at a positive rate, in difference quotient form. -/
def Deriv (f : ℝ → ℝ) (x d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ,
    0 < |y - x| → |y - x| < δ → |(f y - f x) / (y - x) - d| < ε

/-- Section 2.4, with strict concavity. The utility is defined at zero.
The two derivatives are required only on the positive half-line. -/
def Admissible (u : ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, 0 ≤ x → x < y → u x < u y) ∧
  (∀ x y t : ℝ, 0 ≤ x → 0 ≤ y → x ≠ y → 0 < t → t < 1 →
    t * u x + (1 - t) * u y < u (t * x + (1 - t) * y)) ∧
  ∃ du ddu : ℝ → ℝ,
    (∀ x : ℝ, 0 < x → Deriv u x (du x)) ∧
    (∀ x : ℝ, 0 < x → Deriv du x (ddu x)) ∧
    (∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → M < du x)

/-- Station coordinates in path order from the feeder. -/
structure Three where
  a : ℝ
  b : ℝ
  c : ℝ

/-- Squared feeder voltage, squared voltage bounds, station power limits,
parking capacities and the per-vehicle charging limit. -/
structure Grid where
  w0 : ℝ
  lower : Three
  upper : Three
  power : Three
  parking : Three
  charge : ℝ

/-- The three load diagonals and three off-diagonals in the symmetric
edge matrices of (2.3). The feeder diagonal is fixed by the grid. -/
structure W where
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ
  x01 : ℝ
  x12 : ℝ
  x23 : ℝ

/-- Counts are positive integers, embedded into the reals. -/
def Counts (k : Three) : Prop :=
  0 < k.a ∧ 0 < k.b ∧ 0 < k.c ∧
  (∃ n : ℕ, k.a = (n : ℝ)) ∧ (∃ n : ℕ, k.b = (n : ℝ)) ∧ (∃ n : ℕ, k.c = (n : ℝ))

def Valid (g : Grid) : Prop :=
  0 < g.w0 ∧
  (0 < g.lower.a ∧ g.lower.a ≤ g.w0 ∧ g.w0 ≤ g.upper.a) ∧
  (0 < g.lower.b ∧ g.lower.b ≤ g.w0 ∧ g.w0 ≤ g.upper.b) ∧
  (0 < g.lower.c ∧ g.lower.c ≤ g.w0 ∧ g.w0 ≤ g.upper.c) ∧
  (0 < g.power.a ∧ 0 < g.power.b ∧ 0 < g.power.c) ∧
  Counts g.parking ∧ 0 < g.charge

def Population (g : Grid) (z : Three) : Prop :=
  Counts z ∧ z.a ≤ g.parking.a ∧ z.b ≤ g.parking.b ∧ z.c ≤ g.parking.c

/-- Each of the active and reactive losses in (2.4) has this value,
since the line parameters are both one. Arguments are in matrix order. -/
def loss (d x e : ℝ) : ℝ := (d - 2 * x + e) / 2

/-- Equations (2.3)–(2.4), one for each receiving bus.
Active consumption includes every load and active loss in its subtree.
Reactive consumption includes exactly the corresponding reactive losses. -/
def Balance (z p : Three) (w : W) : Prop :=
  w.x01 - w.d1 -
    (z.a * p.a + z.b * p.b + z.c * p.c + (loss w.d1 w.x12 w.d2 + loss w.d2 w.x23 w.d3)) -
    (loss w.d1 w.x12 w.d2 + loss w.d2 w.x23 w.d3) = 0 ∧
  w.x12 - w.d2 - (z.b * p.b + z.c * p.c + loss w.d2 w.x23 w.d3) -
    loss w.d2 w.x23 w.d3 = 0 ∧
  w.x23 - w.d3 - z.c * p.c = 0

/-- Positive diagonals and nonnegative determinants characterize positive
semidefiniteness here, because all voltage floors are positive. -/
def PSD (g : Grid) (w : W) : Prop :=
  0 < g.w0 ∧ 0 < w.d1 ∧ 0 < w.d2 ∧ 0 < w.d3 ∧
  w.x01 ^ 2 ≤ g.w0 * w.d1 ∧ w.x12 ^ 2 ≤ w.d1 * w.d2 ∧ w.x23 ^ 2 ≤ w.d2 * w.d3

/-- The feasible region of (2.6), including the load limits (2.1). -/
def Feasible (g : Grid) (z p : Three) (w : W) : Prop :=
  (0 ≤ p.a ∧ p.a ≤ g.charge ∧ z.a * p.a ≤ g.power.a) ∧
  (0 ≤ p.b ∧ p.b ≤ g.charge ∧ z.b * p.b ≤ g.power.b) ∧
  (0 ≤ p.c ∧ p.c ≤ g.charge ∧ z.c * p.c ≤ g.power.c) ∧
  (g.lower.a ≤ w.d1 ∧ w.d1 ≤ g.upper.a) ∧
  (g.lower.b ≤ w.d2 ∧ w.d2 ≤ g.upper.b) ∧
  (g.lower.c ≤ w.d3 ∧ w.d3 ≤ g.upper.c) ∧
  Balance z p w ∧ PSD g w

/-- For feasible edge matrices, rank one is equivalent to determinant zero. -/
def RankOne (g : Grid) (w : W) : Prop :=
  w.x01 ^ 2 = g.w0 * w.d1 ∧ w.x12 ^ 2 = w.d1 * w.d2 ∧ w.x23 ^ 2 = w.d2 * w.d3

def value (u : ℝ → ℝ) (z p : Three) : ℝ :=
  z.a * u p.a + z.b * u p.b + z.c * u p.c

/-- Equality of objective values forces equality of all per-vehicle rates.
There is no uniqueness assumption on the voltage matrices. -/
def Dominates (u : ℝ → ℝ) (z p q : Three) : Prop :=
  value u z q ≤ value u z p ∧ (value u z q = value u z p → q = p)

/-- The witness is feasible in the original program (2.5) and its relaxation
(2.6). Both comparisons range over real competitors. -/
def Optimal (g : Grid) (u : ℝ → ℝ) (z p : Three) (w : W) : Prop :=
  Feasible g z p w ∧ RankOne g w ∧
  (∀ (q : Three) (v : W), Feasible g z q v → RankOne g v → Dominates u z p q) ∧
  (∀ (q : Three) (v : W), Feasible g z q v → Dominates u z p q)

/-- A violation of Definition 6.1 for the same grid and utility at two
positive, ordered integral population vectors. -/
def Counterexample : Prop :=
  ∃ (g : Grid) (u : ℝ → ℝ) (y z p q : Three) (v w : W),
    Valid g ∧ Admissible u ∧ Population g y ∧ Population g z ∧
    (y.a ≤ z.a ∧ y.b ≤ z.b ∧ y.c ≤ z.c) ∧
    Optimal g u y p v ∧ Optimal g u z q w ∧
    (p.a < q.a ∨ p.b < q.b ∨ p.c < q.c)

end EV

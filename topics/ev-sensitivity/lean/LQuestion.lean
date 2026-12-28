import EQuestion

/-!
Aveklouris, Vlasiou and Zwart, *A Fluid Model of an Electric Vehicle Charging
Network*, Stochastic Systems 12 (2022), 151–180. The question after Lemma 3.1
on p. 158 concerns the aggregate optimizer in (2.7).

Use one class on the tree 0–1–2 with children 3 and 4 of bus 2. Each line has
resistance one. Reactance is one half on 01 and one elsewhere, so the ratios
of resistance to reactance along both paths from the feeder are 2, 1, 1.
-/

noncomputable section

namespace Sens

/-- Coordinates at buses 1, 2, 3 and 4, respectively. -/
structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- The four nonfeeder diagonal entries and the four edge entries of the
symmetric matrices in (2.3). The common feeder entry is 324. -/
structure W where
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ
  d4 : ℝ
  x01 : ℝ
  x12 : ℝ
  x23 : ℝ
  x24 : ℝ

/-- Positive fluid populations strictly inside a parking capacity of 100. -/
def Population (z : Four) : Prop :=
  (0 < z.a ∧ z.a < 100) ∧ (0 < z.b ∧ z.b < 100) ∧
  (0 < z.c ∧ z.c < 100) ∧ (0 < z.d ∧ z.d < 100)

/-- Each active and reactive loss in (2.4) on edges 12, 23 and 24.
The incoming edge 01 belongs to none of the four receiving subtrees. -/
def loss (d x e : ℝ) : ℝ := (d - 2 * x + e) / 2

/-- Equations (2.3)–(2.4) in aggregate loads. At bus 1 the reactive
consumption is multiplied by the incoming reactance of one half. -/
def Balance (x : Four) (w : W) : Prop :=
  w.x01 - w.d1 -
    (x.a + x.b + x.c + x.d +
      (loss w.d1 w.x12 w.d2 + loss w.d2 w.x23 w.d3 + loss w.d2 w.x24 w.d4)) -
    (loss w.d1 w.x12 w.d2 + loss w.d2 w.x23 w.d3 + loss w.d2 w.x24 w.d4) / 2 = 0 ∧
  w.x12 - w.d2 - (x.b + x.c + x.d + (loss w.d2 w.x23 w.d3 + loss w.d2 w.x24 w.d4)) -
    (loss w.d2 w.x23 w.d3 + loss w.d2 w.x24 w.d4) = 0 ∧
  w.x23 - w.d3 - x.c = 0 ∧
  w.x24 - w.d4 - x.d = 0

/-- The positive voltage floors in Feasible make the determinant tests
equivalent to positive semidefiniteness of the edge matrices. -/
def PSD (w : W) : Prop :=
  w.x01 ^ 2 ≤ 324 * w.d1 ∧ w.x12 ^ 2 ≤ w.d1 * w.d2 ∧
  w.x23 ^ 2 ≤ w.d2 * w.d3 ∧ w.x24 ^ 2 ≤ w.d2 * w.d4

/-- For feasible matrices, determinant zero gives rank one in (2.5). -/
def RankOne (w : W) : Prop :=
  w.x01 ^ 2 = 324 * w.d1 ∧ w.x12 ^ 2 = w.d1 * w.d2 ∧
  w.x23 ^ 2 = w.d2 * w.d3 ∧ w.x24 ^ 2 = w.d2 * w.d4

/-- The relaxed program (2.7) with unit charging cap and station limit 100. -/
def Feasible (z x : Four) (w : W) : Prop :=
  (0 ≤ x.a ∧ x.a ≤ z.a ∧ x.a ≤ 100) ∧
  (0 ≤ x.b ∧ x.b ≤ z.b ∧ x.b ≤ 100) ∧
  (0 ≤ x.c ∧ x.c ≤ z.c ∧ x.c ≤ 100) ∧
  (0 ≤ x.d ∧ x.d ≤ z.d ∧ x.d ≤ 100) ∧
  (196 ≤ w.d1 ∧ w.d1 ≤ 324) ∧ (100 ≤ w.d2 ∧ w.d2 ≤ 324) ∧
  (64 ≤ w.d3 ∧ w.d3 ≤ 324) ∧ (64 ≤ w.d4 ∧ w.d4 ≤ 324) ∧
  Balance x w ∧ PSD w

def value (u : ℝ → ℝ) (z x : Four) : ℝ :=
  z.a * u (x.a / z.a) + z.b * u (x.b / z.b) +
  z.c * u (x.c / z.c) + z.d * u (x.d / z.d)

/-- The displayed allocation has a rank-one witness and is uniquely
optimal in aggregate loads even among all relaxed feasible competitors. -/
def Optimal (u : ℝ → ℝ) (z x : Four) (w : W) : Prop :=
  Feasible z x w ∧ RankOne w ∧ ∀ (q : Four) (v : W), Feasible z q v →
    value u z q ≤ value u z x ∧ (value u z q = value u z x → q = x)

def dist (x y : Four) : ℝ :=
  |x.a - y.a| + |x.b - y.b| + |x.c - y.c| + |x.d - y.d|

/-- A single utility and center for which every neighborhood contains
a pair violating any prescribed positive Lipschitz bound. -/
def Counterexample : Prop :=
  ∃ (u : ℝ → ℝ) (c : Four), EV.Admissible u ∧ Population c ∧
    ∀ δ K : ℝ, 0 < δ → 0 < K →
      ∃ (y z x q : Four) (v w : W), Population y ∧ Population z ∧
        dist y c < δ ∧ dist z c < δ ∧
        Optimal u y x v ∧ Optimal u z q w ∧ K * dist y z < dist x q

end Sens

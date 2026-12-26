import GBase

/-!
Independent statement of the objective-gap part of Anonymous,
*When averaging beats the last gradient iterate*, v0.1.0-candidate,
§2, p. 4, and §15, Conjecture 1, p. 19 (doi:10.5281/zenodo.25459872).

The question concerns the supremum over all finite positive dimensions.
The weights are fixed before the instance is chosen.
-/

noncomputable section
namespace Average

/-- A global supporting tangent at each point and an L-Lipschitz slope.
The two support inequalities bound the first-order remainder by
L times the squared distance, so the slope is the gradient. -/
def SmoothConvex {d : ℕ} (L : ℝ) (f : V d → ℝ) (G : V d → V d) : Prop :=
  (∀ x y, f x + dot (G x) (y - x) ≤ f y) ∧
  (∀ x y, sq (G x - G y) ≤ L ^ 2 * sq (x - y))

def Run {n d : ℕ} (L : ℝ) (h : Fin n → ℝ) (G : V d → V d) (x : ℕ → V d) : Prop :=
  ∀ i : Fin n, x (i.val + 1) = x i.val - (h i / L) • G (x i.val)

def Simplex {n : ℕ} (σ : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ σ i) ∧ ∑ i, σ i = 1

def Last (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i => if i.val = n then 1 else 0

def Output {n d : ℕ} (σ : Fin (n + 1) → ℝ) (x : ℕ → V d) : V d :=
  fun j => ∑ i, σ i * x i.val j

/-- All attainable normalized objective gaps for a fixed schedule and output. -/
def Gaps {n : ℕ} (L R : ℝ) (h : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) : Set ℝ :=
  {a | ∃ d : ℕ, 0 < d ∧
    ∃ (f : V d → ℝ) (G : V d → V d) (o : V d) (x : ℕ → V d),
      SmoothConvex L f G ∧ (∀ y, f o ≤ f y) ∧ sq (x 0 - o) ≤ R ^ 2 ∧
      Run L h G x ∧ a = 2 * (f (Output σ x) - f o) / (L * R ^ 2)}

def Score {n : ℕ} (L R : ℝ) (h : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) : ℝ :=
  sSup (Gaps L R h σ)

def BestScore {n : ℕ} (L R : ℝ) (h : Fin n → ℝ) : ℝ :=
  sInf {a | ∃ σ, Simplex σ ∧ a = Score L R h σ}

def Benchmark {n : ℕ} (h : Fin n → ℝ) : ℝ :=
  1 / (1 + 2 * ∑ i, h i)

def Conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (L R : ℝ), 0 < L → 0 < R →
    ∀ h : Fin n → ℝ, (∀ i, 0 < h i) →
      (BestScore L R h < Score L R h (Last n) ↔ Score L R h (Last n) > Benchmark h)

end Average

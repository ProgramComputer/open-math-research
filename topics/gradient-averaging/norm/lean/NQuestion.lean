import GQuestion

/-!
Gradient-norm part of Anonymous, *When averaging beats the last gradient iterate*,
20 December 2026, §2 and Table 2 (p. 4), §15, Conjecture 1 (p. 19),
doi:10.5281/zenodo.25459872.

The squared norms below are unnormalized. Taking the supremum over all finite
positive dimensions precedes minimization over fixed weights.
-/

noncomputable section
namespace Stationarity
open Average

/-- Attainable squared gradient norms at the weighted output. -/
def GapsNorm {n : ℕ} (L R : ℝ) (h : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) : Set ℝ :=
  {a | ∃ d : ℕ, 0 < d ∧
    ∃ (f : V d → ℝ) (G : V d → V d) (o : V d) (x : ℕ → V d),
      SmoothConvex L f G ∧ (∀ y, f o ≤ f y) ∧ Average.sq (x 0 - o) ≤ R ^ 2 ∧
      Run L h G x ∧ a = Average.sq (G (Output σ x))}

/-- Table 2, norm row. Squaring commutes with the supremum of these bounded
nonnegative norms. -/
def Score {n : ℕ} (L R : ℝ) (h : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) : ℝ :=
  sSup (GapsNorm L R h σ) / (L ^ 2 * R ^ 2)

def BestScore {n : ℕ} (L R : ℝ) (h : Fin n → ℝ) : ℝ :=
  sInf {a | ∃ σ, Simplex σ ∧ a = Score L R h σ}

def Benchmark {n : ℕ} (h : Fin n → ℝ) : ℝ :=
  1 / (1 + ∑ i, h i) ^ 2

def Conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (L R : ℝ), 0 < L → 0 < R →
    ∀ h : Fin n → ℝ, (∀ i, 0 < h i) →
      (BestScore L R h < Score L R h (Last n) ↔ Score L R h (Last n) > Benchmark h)

end Stationarity

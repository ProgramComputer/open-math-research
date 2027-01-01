import Mathlib.Algebra.Group.Prod
import Mathlib.Analysis.Real.Sqrt

/-!
Independent target for the proposed multivariate form of (49) in
Rubbens, Bousselmi, Hendrickx and Glineur, arXiv:2506.22764v1,
§5.1, (CNM) and Theorem 7, p. 30, and Remark 16, p. 32.
We specialize to the Euclidean plane and M = 1.
-/

noncomputable section

namespace CubicStep

abbrev Vec := ℝ × ℝ

/-- The entries (11, 12, 22) of a symmetric real matrix. -/
abbrev Sym := ℝ × ℝ × ℝ

def dot (u v : Vec) : ℝ := u.1 * v.1 + u.2 * v.2

def normSq (v : Vec) : ℝ := v.1 ^ 2 + v.2 ^ 2

def act (A : Sym) (v : Vec) : Vec :=
  (A.1 * v.1 + A.2.1 * v.2, A.2.1 * v.1 + A.2.2 * v.2)

/-- At every x, the Fréchet derivative of f is h ↦ ⟨g(x), h⟩. -/
def IsGradient (f : Vec → ℝ) (g : Vec → Vec) : Prop :=
  ∀ x : Vec, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ h : Vec, normSq h < δ ^ 2 →
      (f (x + h) - f x - dot (g x) h) ^ 2 ≤ ε ^ 2 * normSq h

/-- At every x, the Fréchet derivative of g is h ↦ H(x)h. -/
def IsHessian (g : Vec → Vec) (H : Vec → Sym) : Prop :=
  ∀ x : Vec, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ h : Vec, normSq h < δ ^ 2 →
      normSq (g (x + h) - g x - act (H x) h) ≤ ε ^ 2 * normSq h

/-- The Euclidean operator norm of H(x) − H(y) is at most ‖x − y‖. -/
def HessianLipschitz (H : Vec → Sym) : Prop :=
  ∀ x y v : Vec, normSq (act (H x) v - act (H y) v) ≤ normSq (x - y) * normSq v

/-- Cubic model at the current iterate x, evaluated at a candidate next point z. -/
def model (f : Vec → ℝ) (g : Vec → Vec) (H : Vec → Sym) (x z : Vec) : ℝ :=
  f x + dot (g x) (z - x) + dot (z - x) (act (H x) (z - x)) / 2 +
    (Real.sqrt (normSq (z - x))) ^ 3 / 6

/-- A strict violation of (49) at the unique global minimizer of the CNM model. -/
def Claim : Prop :=
  ∃ (f : Vec → ℝ) (g : Vec → Vec) (H : Vec → Sym) (x y : Vec),
    IsGradient f g ∧ IsHessian g H ∧ HessianLipschitz H ∧
    (∀ z : Vec, z ≠ y → model f g H x y < model f g H x z) ∧
    f x - f y < (5 / 12 : ℝ) * (Real.sqrt (Real.sqrt (normSq (g y)))) ^ 3

end CubicStep

end

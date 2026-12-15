import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Data.List.Perm.Basic

/-! Expanded products with independently marked variables.
A word records one selected variable per factor. Each free label contributes a
weakly increasing string of zeros and ones on its successive occurrences. -/
namespace Transfer

inductive Mode where
  | low | free | high
  deriving DecidableEq

abbrev Color := ℕ → Mode
abbrev Form (K : Type) := List (K × ℕ)
abbrev Forms (K : Type) := List (Form K)
abbrev Row (K : Type) := ℤ → K
def pin (σ : Color) (j : ℕ) (v : Mode) : Color := fun i => if i = j then v else σ i

variable {K : Type} [CommSemiring K]

def shift (a : Row K) : Row K := fun i => a (i - 1)
def wt (c : K) (a : Row K) : Row K := fun i => c * a i

/-- Formal expansion, with multiplicity and coefficient. -/
def expand : Forms K → List (K × List ℕ)
  | [] => [(1, [])]
  | L :: F => L.flatMap fun t => (expand F).map fun u => (t.1 * u.1, t.2 :: u.2)

/-- Coefficients of a transformed monomial. A free label can contribute 0
and stay free, or contribute 1 and force every later copy to contribute 1.
On m occurrences there is exactly one such choice for each total from 0 to m. -/
def word : List ℕ → Color → Row K
  | [], _ => fun i => if i = 0 then 1 else 0
  | j :: w, σ =>
      match σ j with
      | .low => word w σ
      | .high => shift (word w σ)
      | .free => word w σ + shift (word w (pin σ j .high))

def coeff (F : Forms K) (σ : Color) : Row K :=
  fun i => ((expand F).map fun t => t.1 * word t.2 σ i).sum

variable [LinearOrder K]
def Rel (a b : Row K) : Prop := ∀ i j : ℤ, i < j → a j * b i ≤ a i * b j

/-- Full coefficient inequalities, including nonadjacent minors and ties. -/
def Statement : Prop :=
  ∀ (R : Type) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] (F : Forms R) (σ : Color),
    Rel (coeff F σ) (shift (coeff F σ)) ∧
    (∀ L : Form R, Rel (coeff F σ) (coeff (L :: F) σ) ∧
      Rel (coeff (L :: F) σ) (shift (coeff F σ))) ∧
    (∀ j : ℕ, σ j = .free →
      Rel (coeff F (pin σ j .low)) (coeff F σ) ∧
      Rel (coeff F σ) (coeff F (pin σ j .high)) ∧
      Rel (coeff F (pin σ j .low)) (coeff F (pin σ j .high)))

def Mode.rank : Mode → ℕ
  | .low => 0
  | .free => 1
  | .high => 2

def Increasing (σ τ : Color) : Prop := ∀ j, (σ j).rank ≤ (τ j).rank

/-- Arbitrarily many simultaneous changes, including multiplying by extra forms.
The final clause states that the support has no internal zeros. -/
def FullStatement : Prop := Statement ∧
  ∀ (R : Type) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] (F : Forms R) (σ : Color),
    (∀ (τ : Color) (extra : Forms R), Increasing σ τ →
      Rel (coeff F σ) (coeff (extra ++ F) τ)) ∧
    (∀ i : ℤ, coeff F σ (i - 1) * coeff F σ (i + 1) ≤ (coeff F σ i)^2) ∧
    (∀ i k j : ℤ, i < k → k < j → 0 < coeff F σ i → 0 < coeff F σ j → 0 < coeff F σ k)

end Transfer

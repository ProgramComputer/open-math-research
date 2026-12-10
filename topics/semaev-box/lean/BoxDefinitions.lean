import BoxResultant
import BoxSpec
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace BoxShift

open MvPolynomial

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Convert the coordinates of a grid point into a monomial exponent. -/
noncomputable def expMon (x : Exp m) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm x

@[simp] lemma expMon_apply (x : Exp m) (i : Fin m) : expMon x i = x i := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply x) i

/-- The polynomial with the indicated monomial offset and power of `f`. -/
noncomputable def shift (f : MvPolynomial (Fin m) R) (u : Exp m) (e : ℕ) :=
  monomial (expMon u) 1 * f ^ e

/-- A polynomial supported in the specified box and with coefficient one at its upper corner. -/
def TopBox (D : ℕ) (f : MvPolynomial (Fin m) R) : Prop :=
  (∀ a ∈ f.support, ∀ i, a i ≤ D) ∧ coeff (expMon (fun _ => D)) f = 1

/-- The shift whose upper budget corner is `x`. -/
noncomputable def gridShift (D : ℕ) (h : Exp m → ℕ) (f : MvPolynomial (Fin m) R)
    (x : Exp m) : MvPolynomial (Fin m) R :=
  shift f (fun i => x i - D * h x) (h x)

/-- The coefficient matrix of the grid shifts with modulus and variable scalings. -/
noncomputable def gridMatrix (D t : ℕ) (M : Finset (Exp m)) (h : Exp m → ℕ)
    (f : MvPolynomial (Fin m) R) (p B : R) : Matrix ↥M ↥M R := fun x y =>
  p ^ (t - h x.val) * coeff (expMon y.val) (gridShift D h f x.val) * B ^ (∑ i, y.val i)

end BoxShift

namespace BoxShift.Semaev
open Finset MvPolynomial
noncomputable section
/-- Lift the curve parameters A,B and target abscissa c to integers.
The m free exponents run through the individual Sylvester degree bound. -/
def polynomial (m : ℕ) (A B c : ℤ) : MvPolynomial (Fin m) ℤ :=
  ∑ e ∈ Fintype.piFinset (fun _ : Fin m => Finset.range (2^(m-1)+1)),
    monomial (expMon e) (coefficient A B c e)

end
end BoxShift.Semaev

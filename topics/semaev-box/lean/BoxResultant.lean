import BoxSpec
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-! Prime-field Semaev polynomials, via the Leibniz expansion of the
Sylvester resultant on integral lifts. The fold replaces each monomial
by the value of a test function and sums with its coefficient. -/
namespace BoxShift.Semaev
noncomputable section
open Finset
abbrev Bi := ℕ → ℕ → ℤ
abbrev Test (m : ℕ) := Exp m → ℕ → ℤ

/-- One entry of a shifted row of S₃(X,T,Y) in descending powers of Y.
The arguments x,t of g are exponents, not field elements. -/
def entry (A B : ℤ) (i j : ℕ) (g : Bi) : Bi := fun x t =>
  if j = i then g (x+2) t - 2*g (x+1) (t+1) + g x (t+2)
  else if j = i+1 then
    -2*(g (x+2) (t+1) + g (x+1) (t+2) + A*(g (x+1) t + g x (t+1)) + 2*B*g x t)
  else if j = i+2 then
    g (x+2) (t+2) - 2*A*g (x+1) (t+1) + A^2*g x t - 4*B*(g (x+1) t + g x (t+1))
  else 0

def rows (A B : ℤ) (σ : ℕ → ℕ) : ℕ → Bi → ℤ
  | 0, g => g 0 0
  | r+1, g => rows A B σ r (entry A B r (σ r) g)

abbrev Perm (D : ℕ) := Equiv.Perm (Fin (D+2))
def col {D : ℕ} (σ : Perm D) (i : ℕ) :=
  if h : i < D+2 then (σ ⟨i,h⟩).val else 0

/-- The last two rows are the old polynomial and its one-column shift.
Moving these two rows to the end has even sign. -/
def block {D : ℕ} (A B : ℤ) (σ : Perm D) (i j : ℕ) (g : Bi) : ℤ :=
  if i + col σ D = D ∧ j + col σ (D+1) = D+1 ∧ j ≤ D then
    rows A B (col σ) D g
  else 0

def resultant (A B : ℤ) (D i j : ℕ) (g : Bi) : ℤ :=
  ∑ σ : Perm D, (Equiv.Perm.sign σ : ℤ) * block A B σ i j g

def combine (A B : ℤ) {m : ℕ} (D : ℕ) (F : Test (m+1))
    (e : Exp m) (i : ℕ) (f : Exp m) (j : ℕ) : ℤ :=
  resultant A B D i j (fun x t => F (Fin.cons x (fun b => e b + f b)) t)

/-- S₂(X,T) = X−T. Each step takes the resultant in Y of the old
polynomial and S₃(X,T,Y), prepending the new free variable X.
For m = 1 this resultant is S₃ itself. The m = 0 branch is unused. -/
def fold (A B : ℤ) : (m : ℕ) → Test m → ℤ
  | 0, _ => 0
  | 1, F => F (fun _ => 1) 0 - F (fun _ => 0) 1
  | m+2, F => fold A B (m+1) fun e i =>
      fold A B (m+1) (combine A B (2^m) F e i)

variable {A B : ℤ} {D m : ℕ}

/-- Coefficient of the free monomial e after the final argument is set to c. -/
def coefficient (A B c : ℤ) (e : Exp m) :=
  fold A B m fun f t => if f = e then c^t else 0

end
end BoxShift.Semaev

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots

open Finset
namespace Vertical

variable {p : ℕ} [Fact p.Prime]
def cubic (A x : ZMod p) := x^3 + A*x

noncomputable def live (A : ZMod p) (S : Finset (ZMod p)) (b : ZMod p) : Finset (ZMod p) :=
  S.filter fun x => ∃ y : ZMod p, y^2 = cubic A x + b

noncomputable def pairs (A : ZMod p) (S : Finset (ZMod p)) : Finset (ZMod p × ZMod p) :=
  (S ×ˢ S).filter fun t => cubic A t.1 ≠ cubic A t.2

end Vertical

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic

open Polynomial
namespace Ladder
structure Rows (W : ℕ → ℝ[X]) : Prop where
  init0 : W 0 = 1
  init1 : W 1 = 1 + X
  init2 : W 2 = 1 + 8*X + 2*X^2
  init3 : W 3 = 1 + 17*X + 30*X^2 + 3*X^3
  init4 : W 4 = 1 + 26*X + 121*X^2 + 82*X^3 + 5*X^4
  init5 : W 5 = 1 + 35*X + 291*X^2 + 562*X^3 + 195*X^4 + 8*X^5
  recur (n : ℕ) : W (n+6) = (1+2*X)*W (n+5) + 6*X*W (n+4) +
    X*(1+7*X-X^2)*W (n+3) + X^2*(1+X)*W (n+2) +
    X^3*(X-1)*W (n+1) - X^4*W n
end Ladder

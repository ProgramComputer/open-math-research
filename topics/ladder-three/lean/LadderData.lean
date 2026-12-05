import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
open Polynomial
namespace Ladder
structure Rows (W : ℕ → ℝ[X]) : Prop where
  init0 : W 0 = 1
  init1 : W 1 = 1 + X
  init2 : W 2 = 1 + 12*X + 2*X^2
  init3 : W 3 = 1 + 33*X + 42*X^2 + 3*X^3
  init4 : W 4 = 1 + 56*X + 274*X^2 + 112*X^3 + 5*X^4
  init5 : W 5 = 1 + 79*X + 901*X^2 + 1252*X^3 + 259*X^4 + 8*X^5
  init6 : W 6 = 1 + 102*X + 2031*X^2 + 7006*X^3 + 4311*X^4 + 552*X^5 + 13*X^6
  init7 : W 7 = 1 + 125*X + 3688*X^2 + 24881*X^3 + 36108*X^4 + 12542*X^5 + 1115*X^6 + 21*X^7
  init8 : W 8 = 1 + 148*X + 5874*X^2 + 65408*X^3 + 188297*X^4 + 144978*X^5 + 32682*X^6 + 2170*X^7 + 34*X^8
  init9 : W 9 = 1 + 171*X + 8589*X^2 + 140408*X^3 + 698183*X^4 + 1038856*X^5 + 492896*X^6 + 78798*X^7 + 4110*X^8 + 55*X^9
  recur (n : ℕ) : W (n+10) = (1+2*X)*W (n+9) + 13*X*W (n+8) +
    X*(7+4*X-X^2)*W (n+7) + X*(1-X-4*X^2)*W (n+6) -
    X^2*(2+11*X+X^2)*W (n+5) - X^3*(9+2*X)*W (n+4) -
    X^3*(2-4*X+X^2)*W (n+3) + 2*X^4*W (n+2) + X^5*W n
end Ladder

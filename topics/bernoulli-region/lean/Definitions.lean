import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

noncomputable section
namespace Tilt
open Real

def L (u : ℝ) := cosh u / sinh u - 1 / u
def X (u : ℝ) := 1 + u * L u
def Q (u : ℝ) := X u ^ 2 - u ^ 2
def J (u : ℝ) := X u - u
def C (u : ℝ) := X u + u
def H (u : ℝ) := 1 + L u

end Tilt
end

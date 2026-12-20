import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

noncomputable section
namespace PowerOrder

def delta (p x a : ℝ) : ℝ := (x+a)^p - x^p

lemma delta_pos {p x a : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (ha : 0 < a) :
    0 < delta p x a :=
  sub_pos.mpr (Real.rpow_lt_rpow hx (lt_add_of_pos_right x ha) hp)

def coeff (p a b s : ℝ) : ℝ := ((s+a)^p - (s+b)^p) / delta p s a

def leftD (p x z : ℝ) : ℝ := 1/(z-x) - p*x^(p-1)/(z^p-x^p)

def rightD (p x z : ℝ) : ℝ := p*z^(p-1)/(z^p-x^p) - 1/(z-x)

end PowerOrder

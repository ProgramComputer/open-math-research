import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar Krichevsky–Trofimov potential and the prediction for round n+1. -/
namespace Gossip
noncomputable section

def F (n : ℕ) (s : ℝ) : ℝ :=
  2^n * Real.Gamma (((n:ℝ)+1+s)/2) * Real.Gamma (((n:ℝ)+1-s)/2) /
    (Real.pi * (n.factorial : ℝ))

def h (n : ℕ) (s : ℝ) : ℝ := s * F n s / ((n:ℝ)+1)

def gap (n : ℕ) (s a : ℝ) : ℝ := F n s + a * h n s - F (n+1) (s+a)

end
end Gossip

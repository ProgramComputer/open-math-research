import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Split

/-- KT potential with unit endowment. -/
noncomputable def pot (t : ℕ) (s : ℝ) : ℝ :=
  2^t * Real.Gamma (((t:ℝ)+1+s)/2) * Real.Gamma (((t:ℝ)+1-s)/2) /
    (Real.pi * (t.factorial : ℝ))

end Split

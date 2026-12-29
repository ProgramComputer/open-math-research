import Definitions

noncomputable section
namespace Tilt

def absc (a s : ℝ) := (X s - J a) / s
def high (a s : ℝ) := J a * Real.sqrt (1 - Q s / Q a) / s
def Valid (m d : ℝ) : Prop :=
  ∀ a s : ℝ, 0 < a → a < s → m = absc a s → d < high a s

end Tilt
end

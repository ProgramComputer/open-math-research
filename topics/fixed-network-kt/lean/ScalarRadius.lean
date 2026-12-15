import ScalarMatrix
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic

namespace Gossip

/-- The disagreement operator has complex spectral radius strictly below one. -/
def Stable {N : ℕ} (W : Mat N) : Prop :=
  spectralRadius ℂ ((W - J N).map Complex.ofReal) < 1

end Gossip

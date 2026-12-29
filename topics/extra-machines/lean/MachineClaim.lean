import MachineModel
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Epstein and van Stee, Section 4.2 after Theorem 9 and Section 5.
A fixed input beats the one-machine comparison by a factor uniformly
separated from one. A constant family of policies models a deterministic
algorithm. All random choices may be sampled before any arrivals. -/

open MeasureTheory
noncomputable section
namespace Extra

def Claim : Prop :=
  ∀ m : ℕ, 0 < m →
    let n := 2 * size (m+1)
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Ω → Policy m n),
      (∀ x : Input, x.legal n →
        Measurable (fun w => x.total ((A w).run x)) ∧
        Integrable (fun w => x.total ((A w).run x)) μ) →
      ∃ (x : Input) (s : Start), x.legal n ∧ x.serial s ∧
        (1 + 1 / (n : ℝ)) * x.total s <
          ∫ w, x.total ((A w).run x) ∂μ

end Extra
end

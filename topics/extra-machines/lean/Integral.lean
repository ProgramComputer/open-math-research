import MachineClaim
import Law

/-! Take outer probabilities even for sets defined by individual starts.
A measurable high-cost event suffices for the expected-cost lower bound. -/

open MeasureTheory
noncomputable section
namespace Extra

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def byMeasure : Law Ω where
  p := μ.real
  empty := measureReal_empty
  full := probReal_univ
  mono := fun h => measureReal_mono h
  union := fun s t => measureReal_union_le s t

theorem threshold_integral {m n : ℕ} (A : Ω → Policy m n)
    (hf : ∀ x : Input, x.legal n →
        Measurable (fun w => x.total ((A w).run x)) ∧
        Integrable (fun w => x.total ((A w).run x)) μ) :
    Threshold Ω A (byMeasure μ) (fun x => ∫ w, x.total ((A w).run x) ∂μ) := by
  intro x hx s c hc h
  let f := fun w => x.total ((A w).run x)
  let B := {w | base x + c ≤ f w}
  have hb : MeasurableSet B := measurableSet_le measurable_const (hf x hx).1
  have hinc : s ⊆ B := fun w hw => h w hw
  have mono : (byMeasure μ).p s ≤ μ.real B := measureReal_mono hinc
  have hi : Integrable (B.indicator fun _ => c) μ := (integrable_const c).indicator hb
  have hl (w) : base x + B.indicator (fun _ => c) w ≤ f w := by
    by_cases e : w ∈ B
    · rw [Set.indicator_of_mem e]
      exact e
    rw [Set.indicator_of_notMem e, add_zero]
    exact Finset.sum_le_sum fun j hj =>
      ((A w).ok x hx).1 j hj |>.trans (le_add_of_nonneg_right (hx.2.1 j hj).2.1.le)
  calc
    base x + c * (byMeasure μ).p s ≤ base x + c * μ.real B :=
      add_le_add_right (mul_le_mul_of_nonneg_left mono hc) _
    _ = ∫ w, base x + B.indicator (fun _ => c) w ∂μ := by
      rw [integral_add (integrable_const _) hi, integral_const, probReal_univ,
        one_smul, integral_indicator_const _ hb, smul_eq_mul, mul_comm c]
    _ ≤ ∫ w, f w ∂μ :=
      integral_mono ((integrable_const (base x)).add hi) (hf x hx).2 hl

end Extra
end

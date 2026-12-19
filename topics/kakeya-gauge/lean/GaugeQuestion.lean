import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Chen, Yan and Zhong, arXiv:2304.03633v2, pp. 1–2, record the question left by
Keich. Can a planar Besicovitch set have zero Hausdorff measure for the gauge
d² log(1/d)? We require vanishing also at d² log(1/d) log log(1/d).

The coordinates and unit vectors are Euclidean. For every scale and budget
the same set must have a finite cover by open Euclidean balls of diameters
d, paying less than the budget for each gauge. This directly witnesses
Hausdorff measure zero, since finite ball covers are countable covers.
-/

namespace Needle

def Claim : Prop :=
  ∃ E : Set (ℝ × ℝ), IsCompact E ∧ MeasureTheory.volume E = 0 ∧
    (∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 →
      ∃ p : ℝ × ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, (p.1 + s * u, p.2 + s * v) ∈ E) ∧
    ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ × ℝ) (d : ι → ℝ),
        (∀ i, 0 < d i ∧ d i < δ ∧ d i < 1 / Real.exp 1) ∧
        (∀ p ∈ E, ∃ i, (p.1 - (c i).1) ^ 2 + (p.2 - (c i).2) ^ 2 < (d i / 2) ^ 2) ∧
        (∑ i, d i ^ 2 * Real.log (1 / d i)) < ε ∧
        (∑ i, d i ^ 2 * Real.log (1 / d i) * Real.log (Real.log (1 / d i))) < ε

end Needle

import OrderedWindowSample

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances

/-- Separated signed windows at every exterior rank give a single ordered
family of distinct negative roots below the integer-angle seam. -/
theorem original_ordered_roots_from_windows {n k : ℕ} (hn : 251≤n)
    (hk : 2≤k) (hkn : k≤n)
    (each : ∀ i : Fin (uniformJoinRank n),
      let u := intermediateExteriorScale n k (i.val+1)
      ∃ w ∈ Set.Ioo ((17/20:ℝ)*u) ((23/20:ℝ)*u),
        (enumerator n k).eval (-w) = 0 ∧
        0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-w)) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) :=
  original_ordered_roots_before_sample hn hk hkn (small_row_last_scale_cap hn hk hkn) each

#print axioms original_ordered_roots_from_windows
end RepositoryQuotientAudit

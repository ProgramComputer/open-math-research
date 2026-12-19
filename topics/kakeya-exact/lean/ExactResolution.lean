import ExactQuestion
import ExactUpper
import ExactIncidence
import ExactLower
import ExactSample

namespace ExactGauge

theorem classification (h : ℝ → ℝ) (hg : Gauge h) :
    (Summable (weight h) → ∀ s, Kakeya s → ¬FiniteCost s h) ∧
    (¬Summable (weight h) → ∃ s, Kakeya s ∧ NullCost s h) := by
  refine ⟨?_, upper h hg⟩
  intro hs s hk hf
  have hh : ∀ d, 0 ≤ d → 0 ≤ h d := by
    intro d hd
    have he := hg.2.1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hd) hd
    rwa [hg.1] at he
  exact lower incidence h (weight h) hh (fun j => (weight_pos hh j).le)
    (expensive hh) hs s (sample s hk) (box_of_finite s h hk hg hf)

theorem resolution : Claim := by
  rintro ⟨h, hg, hpos, K, hk, hf⟩
  obtain ⟨h₁, h₂⟩ := classification h hg
  obtain ⟨s, hs, hzero⟩ := h₂ (fun he => h₁ he K hk hf)
  exact hpos s hs hzero

#print axioms classification
#print axioms resolution

end ExactGauge

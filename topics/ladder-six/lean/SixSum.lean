import SixStatement
import SixParts

namespace Six

open Polynomial
open scoped Classical

/-- A single ladder with a nonsplit cap-six polynomial refutes the classification. -/
theorem violates (h : ¬ (poly 6 89).Splits) : ¬ cutoff := by
  intro hc
  have hp := ((hc 6 (by decide)).mpr le_rfl) 89 (by decide)
  obtain ⟨r, q, hd, _, hr, _, _, _, hroots, _, _⟩ := hp
  apply h
  rw [splits_iff_card_roots, hd, hroots]
  change (Finset.univ.image r).card = 89
  rw [Finset.card_image_of_injective _ hr.injective]
  simp

/-- Legal packings correspond to edge subsets whose connected components
all meet the size cap. -/
theorem poly_sum (s n : ℕ) :
    poly s n = ∑ A ∈ (grid n).powerset,
      if Small s (blocks A) then (X : ℝ[X]) ^ (blocks A).card else 0 := by
  rw [← Finset.sum_filter, poly]
  symm
  refine Finset.sum_bij (fun A _ => blocks A) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A hA
    obtain ⟨hsubset, hsmall⟩ := Finset.mem_filter.mp hA
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, blocks_valid A, hsmall⟩
    intro a ha
    exact Finset.mem_powerset.mpr
      ((block_subset ha).trans (Finset.mem_powerset.mp hsubset))
  · intro A _ B _ h
    simpa only [edges_blocks] using congrArg edges h
  · intro p hp
    obtain ⟨hp', hv, hs⟩ := Finset.mem_filter.mp hp
    have hblocks : blocks (edges p) = p :=
      valid_unique (blocks_valid (edges p)) hv (edges_blocks (edges p))
    refine ⟨edges p, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, hblocks⟩
    · intro e he
      obtain ⟨a, ha, hea⟩ := mem_edges.mp he
      exact Finset.mem_powerset.mp (Finset.mem_powerset.mp hp' ha) hea
    · simpa only [hblocks] using hs

end Six

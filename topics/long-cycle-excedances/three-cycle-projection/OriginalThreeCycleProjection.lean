import OriginalFourTerms
import ProjectedFourTerms
import ThreeCyclePhysical
import ThreeCycleProducts
import ThreeCycleWeightedSum
import PhysicalTripleSigns
import BoxGeometry
import RadialLedger

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real Finset LongCycleBounds.Band OpenMathResearch.LongCycleExcedances

/-- Project the two actual consecutive permutation rows through the first
four-cycle successor. The cutoff atom has its original successor sign. -/
theorem original_three_cycle_projection {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < 4*k)
    (x r u v : ℝ) :
    let t := -exp (-x)
    let M := scaledMoment r t
    let B (i : ℕ) := 2*allowedCycleMoment k r t i/(i:ℝ)
    let D := cycleRestrict k (cycleShift u v M)
    cycleShift u v (fun m => twoCycleNormalizedRow k m r t) n =
      D n + cycleConv B D n + cycleConv B (cycleConv B D) n/2 -
      v*M k*(B (n+1-k)+cycleConv B B (n+1-k)/2) -
      (if n+1=4*k then v*(M k*(B k)^3/6) else 0) := by
  dsimp only
  apply projected_pointed_cycle_row (by omega) hkn hn
  intro m hm
  have hmem : m=n ∨ m=n+1 := by simpa only [mem_insert,mem_singleton] using hm
  rw [original_four_term_row hk (by omega : k ≤ m) (by omega : m ≤ 4*k) x r]
  dsimp only
  let t := -exp (-x)
  let A := allowedCycleMoment k r t
  let B (i : ℕ) := 2*A i/(i:ℝ)
  change A m + (∑ i ∈ range (m+1), B i*A (m-i)) +
    (∑ i ∈ range (m+1), ∑ j ∈ range (m-i+1), B i*B j*A (m-i-j))/2 +
    (if m=4*k then A k*(B k)^3 else 0)/6 =
    A m + cycleConv B A m + cycleConv B (cycleConv B A) m/2 +
      cycleAtom (4*k) (scaledMoment r t k*(B k)^3/6) m
  have ak : A k=scaledMoment r t k := if_pos (Nat.le_refl _)
  have two : cycleConv B (cycleConv B A) m =
      ∑ i ∈ range (m+1), ∑ j ∈ range (m-i+1), B i*B j*A (m-i-j) := by
    simp only [cycleConv,mul_sum,mul_assoc]
  rw [two,cycleAtom,ak]
  by_cases he : m=4*k <;> simp [he,cycleConv]

#print axioms original_three_cycle_projection
end RepositoryQuotientAudit

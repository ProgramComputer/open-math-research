import OriginalAllLargeSizes
import IntermediateOrderedExterior
import IntermediateAngularMiddle
import RepositoryThroughFirstSplit

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleBounds LongCycleFinite Real OpenMathResearch.LongCycleExcedances

/-- Genuine intermediate-size rows with lower aspect between two and three.
The exterior witnesses and the complete integer cells use the same seam. -/
theorem original_intermediate_upper_three_interlacing {n k : ℕ}
    (hsize : 10000 ≤ 3*k) (hN : n < 10000) (hlo : 2*k ≤ n) (hhi : n ≤ 3*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hk : 2 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hn : 1000 ≤ n := by omega
  obtain ⟨f,hf,hfront⟩ := original_exterior_roots_on_both_ranges hn hN
    (Or.inr ⟨by omega,hlo,by omega⟩)
  obtain ⟨m,hm,hmiddle⟩ := intermediate_determinant_middle_witnesses (k:=k) (by omega)
    (enumerator n k) (enumerator (n+1) k)
    (fun θ hS hC hmid => by
      have h := (by norm_num : (0:ℝ) < 19697/10^6).trans
        (original_small_aspect_upper_three_determinant hsize hk hlo hhi hS hC hmid)
      simpa only [scaledOriginalDeterminant,angularOriginalRow_eq_eval] using h)
  obtain ⟨hstart,hhalf,_,he⟩ := intermediate_integer_middle_first_sample (show 144 ≤ n by omega)
  have hc : exp (-exteriorIntegerSeamLog n) ≤ 1 :=
    he.le.trans (angular_modulus_lt_one ⟨hstart,hhalf⟩).le
  obtain ⟨u,hmono,hw⟩ := join_signed_root_moduli (P:=(enumerator n k).eval)
    (Q:=(enumerator (n+1) k).eval) (exp_pos _) hc f hf hfront m hm hmiddle
  exact original_interlacing_of_literal_half_roots hk hkn u hmono hw

/-- For every cutoff at least 3334, all admissible original consecutive
permutation rows have strict reduced and weak original interlacing. -/
theorem original_all_sizes_cutoff_3334 {n k : ℕ} (hk : 3334 ≤ k) (hkn : k ≤ n) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  by_cases large : 10000 ≤ n
  · exact original_all_large_sizes large (by omega) hkn
  by_cases first : n < 2*k
  · exact original_through_first_split (by omega) hkn first
  exact original_intermediate_upper_three_interlacing (by omega) (by omega) (by omega) (by omega)

#print axioms original_intermediate_upper_three_interlacing
#print axioms original_all_sizes_cutoff_3334
end RepositoryQuotientAudit

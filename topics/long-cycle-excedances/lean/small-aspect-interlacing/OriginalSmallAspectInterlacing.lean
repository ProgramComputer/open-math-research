import SmallAspectDeterminant
import RepositoryBoundedInterlacing

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleBounds LongCycleFinite Real OpenMathResearch.LongCycleExcedances

/-- All negative roots of the reduced, literal consecutive permutation rows
strictly interlace between aspects two and four. The original pair interlaces weakly. -/
theorem original_small_aspect_interlacing {n k : ℕ} (hn : 10000 ≤ n) (hk : 2 ≤ k)
    (hl : 2*k ≤ n) (hu : n ≤ 4*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hkn : k ≤ n := by omega
  obtain ⟨f,hf,hfront⟩ := original_all_aspect_exterior hn hk hkn
  obtain ⟨m,hm,hmiddle⟩ := bounded_determinant_middle_witnesses (k:=k) hn
    (enumerator n k) (enumerator (n+1) k)
    (fun θ hS hC hmid => by
      have h := (by norm_num : (0:ℝ) < 19697/10^6).trans
        (original_small_aspect_determinant hn hk hl hu hS hC hmid)
      simpa only [scaledOriginalDeterminant,angularOriginalRow_eq_eval] using h)
  obtain ⟨hstart,hhalf,_,he⟩ := integer_middle_first_sample hn
  have hc : exp (-exteriorIntegerSeamLog n) ≤ 1 :=
    he.le.trans (angular_modulus_lt_one ⟨hstart,hhalf⟩).le
  obtain ⟨u,hmono,hw⟩ := join_signed_root_moduli (P:=(enumerator n k).eval)
    (Q:=(enumerator (n+1) k).eval) (exp_pos _) hc f hf hfront m hm hmiddle
  exact original_interlacing_of_literal_half_roots hk hkn u hmono hw

#print axioms original_small_aspect_interlacing
end RepositoryQuotientAudit

import IntermediateAngularMiddle
import FrontMiddleWitnesses
import OriginalLiteralHalfRoots

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real OpenMathResearch.LongCycleExcedances

/-- Exterior witnesses and positivity of the angular comparison for the actual
adjacent rows give strict reduced and weak original interlacing. -/
theorem original_intermediate_interlacing_of_seam {n k : ℕ}
    (hn : 144 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hfront : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i))
    (hD : ∀ θ : ℝ, 0<sin θ → 0≤cos θ → 6/5≤(n:ℝ)*sin θ^2 →
      let x := -exp (-angleCoordinate θ)
      0 < (k:ℝ)/sin θ*(sin ((n:ℝ)*θ+θ)*
        (angularRowScale n θ*(enumerator n k).eval x) -
        sin ((n:ℝ)*θ)*(angularRowScale (n+1) θ*(enumerator (n+1) k).eval x))) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  obtain ⟨f,hf,hfroot⟩ := hfront
  obtain ⟨m,hm,hmiddle⟩ := intermediate_determinant_middle_witnesses (k:=k) hn
    (enumerator n k) (enumerator (n+1) k) hD
  obtain ⟨hstart,hhalf,_,he⟩ := intermediate_integer_middle_first_sample hn
  have hc : exp (-exteriorIntegerSeamLog n) ≤ 1 :=
    he.le.trans (angular_modulus_lt_one ⟨hstart,hhalf⟩).le
  obtain ⟨u,hmono,hw⟩ := join_signed_root_moduli (P:=(enumerator n k).eval)
    (Q:=(enumerator (n+1) k).eval) (exp_pos _) hc f hf hfroot m hm hmiddle
  exact original_interlacing_of_literal_half_roots hk hkn u hmono hw

#print axioms original_intermediate_interlacing_of_seam
end RepositoryQuotientAudit

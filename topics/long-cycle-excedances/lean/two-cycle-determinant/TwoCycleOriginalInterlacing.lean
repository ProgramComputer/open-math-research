import TwoCycleOriginalDeterminant
import IntermediateAngularMiddle
import OriginalFiniteExterior
import IntermediateOrderedExterior
import OriginalLiteralHalfRoots
import FrontMiddleWitnesses

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real Polynomial LongCycles LongCycleFinite OpenMathResearch.LongCycleExcedances

private def twoCycleRowPolynomial (m k : ℕ) : ℝ[X] := C ((m:ℝ)/2)*enumerator m k

private theorem two_cycle_angular_eval {m k : ℕ} (hm : 0 < m) (θ : ℝ) :
    let r := π/sin θ
    let t := -exp (-(r*cos θ))
    twoCycleNormalizedRow k m r t =
      angularRowScale m θ*(twoCycleRowPolynomial m k).eval (-exp (-angleCoordinate θ)) := by
  have hn := angular_row_normalization m (enumerator m k) θ
  dsimp only at hn ⊢
  rw [twoCycleRowPolynomial,eval_mul,eval_C,
    show angularRowScale m θ*((m:ℝ)/2*(enumerator m k).eval (-exp (-angleCoordinate θ))) =
      (m:ℝ)/2*(angularRowScale m θ*(enumerator m k).eval (-exp (-angleCoordinate θ))) by ring,←hn]
  have hfac : (m.factorial:ℝ) = m*((m-1).factorial:ℝ) := by exact_mod_cast (Nat.mul_factorial_pred hm.ne').symm
  rw [twoCycleNormalizedRow,hfac]
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hm',show ((m-1).factorial:ℝ) ≠ 0 by exact_mod_cast (m-1).factorial_ne_zero]
  <;> ring

/-- Whole-polynomial interlacing for the actual intermediate two-cycle
range, using the original successor at unchanged cutoff. -/
theorem original_intermediate_two_cycle_interlacing {n k : ℕ} (hn : 251 ≤ n)
    (hN : n < 10000) (hk : 8 ≤ k) (hlo : 2*k ≤ n) (hhi : n+1 < 3*k) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  let P := twoCycleRowPolynomial n k
  let Q := twoCycleRowPolynomial (n+1) k
  obtain ⟨m,hm,hM⟩ := intermediate_determinant_middle_witnesses (k:=1) (by omega : 144 ≤ n) P Q (by
    intro θ hS hC hU
    dsimp only
    have h := (by norm_num : (0:ℝ)<1/12).trans (two_cycle_original_determinant (by omega : 192 ≤ n)
      (by omega : 2 ≤ k) hlo hhi hS hC hU)
    dsimp only at h
    rw [two_cycle_angular_eval (by omega : 0<n),two_cycle_angular_eval (by omega : 0<n+1)] at h
    dsimp only at h
    simpa only [P,Q,Nat.cast_one,div_eq_mul_inv,mul_sub] using (by
      convert h using 1 <;> ring))
  have hfront : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧ (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) := by
    by_cases hs : n < 1000
    · exact original_small_intermediate_ordered_exterior hn hs hk hlo
    · exact original_intermediate_exterior_roots_from_two (by omega) hN hlo (by omega)
  obtain ⟨f,hf,front⟩ := hfront
  have H (i) : exp (-exteriorIntegerSeamLog n) < m i ∧ m i < 1 ∧
      (enumerator n k).eval (-m i)=0 ∧
      0 < (-1:ℝ)^(uniformJoinRank n+1+i.val+1)*(enumerator (n+1) k).eval (-m i) := by
    obtain ⟨hl,hr,hz,hs⟩ := hM i
    simp only [P,Q,twoCycleRowPolynomial,eval_mul,eval_C] at hz hs
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hpos : 0 < ((n+1:ℕ):ℝ)/2 := by positivity
    refine ⟨hl,hr,(mul_eq_zero.mp hz).resolve_left (div_pos hn' (by norm_num)).ne',?_⟩
    rw [mul_left_comm] at hs
    exact pos_of_mul_pos_right hs hpos.le
  obtain ⟨hs,hπ,_,he⟩ := intermediate_integer_middle_first_sample (by omega : 144 ≤ n)
  have hcap : exp (-exteriorIntegerSeamLog n) ≤ 1 := he.le.trans (angular_modulus_lt_one ⟨hs,hπ⟩).le
  obtain ⟨out,hmono,hw⟩ := join_signed_root_moduli (P:=(enumerator n k).eval)
    (Q:=(enumerator (n+1) k).eval) (exp_pos _) hcap f hf front m hm H
  exact original_interlacing_of_literal_half_roots (by omega) (by omega) out hmono hw

#print axioms original_intermediate_two_cycle_interlacing
end RepositoryQuotientAudit

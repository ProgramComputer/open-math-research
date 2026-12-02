import TwoCycleRow
import IntermediateAngularMiddle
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

/-- A positive determinant of the size-pointed original rows gives the
full root lists once the exterior moduli precede the integer sample. -/
theorem original_interlacing_from_pointed_middle {n k : ℕ} (hn : 144 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n)
    (hD : ∀ θ : ℝ, 0 < sin θ → 0 ≤ cos θ → 6/5 ≤ (n:ℝ)*sin θ^2 →
      let r := π/sin θ
      let t := -exp (-(r*cos θ))
      let α := (n:ℝ)*θ
      0 < sin (α+θ)/sin θ*twoCycleNormalizedRow k n r t -
        sin α/sin θ*twoCycleNormalizedRow k (n+1) r t)
    (hfront : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧ (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  let P := twoCycleRowPolynomial n k
  let Q := twoCycleRowPolynomial (n+1) k
  obtain ⟨m,hm,hM⟩ := intermediate_determinant_middle_witnesses (k:=1) hn P Q (by
    intro θ hS hC hU
    dsimp only
    have h := hD θ hS hC hU
    dsimp only at h
    rw [two_cycle_angular_eval (by omega : 0<n),two_cycle_angular_eval (by omega : 0<n+1)] at h
    change 0 < (1:ℝ)/sin θ*(sin ((n:ℝ)*θ+θ)*_ - sin ((n:ℝ)*θ)*_)
    convert h using 1 <;> ring)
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
  obtain ⟨hs,hπ,_,he⟩ := intermediate_integer_middle_first_sample hn
  have hcap : exp (-exteriorIntegerSeamLog n) ≤ 1 := he.le.trans (angular_modulus_lt_one ⟨hs,hπ⟩).le
  obtain ⟨out,hmono,hw⟩ := join_signed_root_moduli (P:=(enumerator n k).eval)
    (Q:=(enumerator (n+1) k).eval) (exp_pos _) hcap f hf front m hm H
  exact original_interlacing_of_literal_half_roots hk hkn out hmono hw

#print axioms original_interlacing_from_pointed_middle
end RepositoryQuotientAudit

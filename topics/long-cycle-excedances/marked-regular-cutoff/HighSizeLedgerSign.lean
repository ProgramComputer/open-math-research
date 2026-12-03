import RepositoryLedgerGapSigns

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Finset LongCycles OpenMathResearch.LongCycleExcedances IntegerSign TruncatedRows

/-- A 48-bit downwards-rounded insertion table accumulates at most sixteen
times the size-1024 coefficient allowance through size 16384. -/
theorem high_size_prefix_error (k n w : ℕ) (hk : 2 ≤ k) (hn : n ≤ 16384)
    (words : List ℕ) (rows : ∀ i < w, decode 48 (words[i]?.getD 0) =
      lowerRows 48 k (by omega) (compactCycleWeight k) n i) (y : ℝ) (hy : 0 ≤ y) :
    |prefixEval (canonicalReducedRow n k) w y -
      ∑ i ∈ range w,(compactCoeff words i:ℝ)*(-y)^i| ≤
      (16/(2:ℝ)^36)*∑ i ∈ range w,(compactCoeff words i:ℝ)*y^i := by
  let low := lowerRows 48 k (by omega) (compactCycleWeight k) n
  have read (t : ℝ) : (∑ i ∈ range w,(compactCoeff words i:ℝ)*t^i) =
      ∑ i ∈ range w,(low i:ℝ)*t^i := by
    apply sum_congr rfl
    intro i hi
    simp only [compactCoeff,Int.cast_natCast,rows i (mem_range.mp hi),low]
  rw [read,read]
  have hn' : (n:ℝ) ≤ 16384 := by exact_mod_cast hn
  have hs : (n:ℝ) * (1/2^(48-1 : ℕ)) ≤ 1/2 := by norm_num; linarith
  apply (signed_prefix_error (by positivity) hs y hy _ _
    (fun i _ => compact_all_original 48 k (by decide) hk n i)).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy _))
  norm_num
  linarith only [hn']

/-- Every exact comparison here uses integer arithmetic, with the
geometric majorant for coefficients beyond the supplied prefix. -/
def highSizePoint (n : ℕ) (words : List ℕ) (d : WitnessLedger.Dyadic) (s : ℤ) : Bool :=
  let w := words.length
  let p : ℤ := d.num
  let D : ℕ := 2^d.bits
  let U := ((w:ℤ)+1)^n
  let V := ((w:ℤ)+2)^n
  let Z := (D:ℤ)*U-p*V
  let cs := firstCoeffs (compactCoeff words) w
  let M := s*roundedRatio p D cs-2-16*uncertainty p D cs
  decide (0<D ∧ 0≤p ∧ 2*p≤(D:ℤ) ∧ (s=1 ∨ s= -1) ∧
    0<Z ∧ (D:ℤ)*U^2*p^w < M*(D:ℤ)^w*Z)

theorem original_high_size_ledger_sign {k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ 16384)
    (words : List ℕ) (d : WitnessLedger.Dyadic) (s : ℤ)
    (rows : ∀ i < words.length, decode 48 (words[i]?.getD 0) =
      lowerRows 48 k (by omega) (compactCycleWeight k) n i)
    (checked : highSizePoint n words d s=true) : originalLedgerSign k n d s := by
  let w := words.length
  let p : ℤ := d.num
  let D : ℕ := 2^d.bits
  let cs := firstCoeffs (compactCoeff words) w
  let y : ℚ := (p:ℚ)/D
  unfold highSizePoint at checked
  obtain ⟨hd,hp,hpD,hs,hz,hm⟩ := of_decide_eq_true checked
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hp' : (0:ℤ) ≤ p := hp
  have hpD' : 2*p ≤ (D:ℤ) := hpD
  have hy : 0 ≤ y := div_nonneg (by exact_mod_cast hp') hD.le
  have hu : y ≤ 1/2 := by
    apply (div_le_iff₀ hD).2
    have h : 2*(p:ℚ) ≤ D := by exact_mod_cast hpD'
    linarith
  have hσ : |(s:ℚ)|=1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  obtain ⟨hq,hm'⟩ := integer_tail_margin n w D p _ hd hz hm
  change rationalTailRatio n w y < 1 at hq
  change rationalTailBound n w y < ((s*roundedRatio p D cs-2-16*uncertainty p D cs:ℤ):ℚ) at hm'
  have coord : d.value=y := by simp [WitnessLedger.Dyadic.value,y,p,D]
  change 0 < (s:ℝ)*(canonicalReducedRow n k).eval (-(d.value:ℝ))
  rw [coord]
  apply signed_eval_pos_of_prefix_margin _ n w (by exact_mod_cast hy) le_rfl
  · rw [← rationalTailRatio_cast]
    exact_mod_cast hq
  · exact fun i _ => canonical_coeff_envelope n k i hk
  · exact_mod_cast hσ
  · rw [← rationalTailBound_cast]
    have hlo := signed_lower hy hu hσ cs
    rw [← roundedRatio_eq p D] at hlo
    change (s:ℚ)*(roundedRatio p D cs : ℚ)-2 ≤ (s:ℚ)*horner y (firstCoeffs (compactCoeff words) w) at hlo
    rw [horner_first] at hlo
    have cast_le {u v : ℚ} (h : u ≤ v) : (u:ℝ) ≤ (v:ℝ) := by exact_mod_cast h
    have hrounded : (s:ℝ)*(roundedRatio p D cs : ℝ)-2 ≤
        (s:ℝ)*∑ i ∈ range w, (compactCoeff words i:ℝ)*(-(y:ℝ))^i := by
      have h := cast_le hlo
      push_cast at h
      exact h
    have hub := uncertainty_upper p D (compactCoeff words) w hy
    change (∑ i ∈ range w,(compactCoeff words i:ℚ)*y^i)/2^36 ≤ (uncertainty p D cs:ℚ) at hub
    have hub' := cast_le hub
    push_cast at hub'
    have hupper : (16/(2:ℝ)^36)*(∑ i ∈ range w,(compactCoeff words i:ℝ)*(y:ℝ)^i) ≤
        16*(uncertainty p D cs:ℝ) := by linarith only [hub']
    have hmarg := compressed_lower (by exact_mod_cast hσ : |(s:ℝ)|=1)
      (high_size_prefix_error k n w hk hn words rows (y:ℝ) (by exact_mod_cast hy)) hupper hrounded
    refine lt_of_lt_of_le ?_ hmarg
    exact_mod_cast hm'

#print axioms high_size_prefix_error
#print axioms original_high_size_ledger_sign
end RepositoryQuotientAudit

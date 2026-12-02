import RepositoryWidePhaseTransfer
import RepositoryMiddleLevelSelection
import MediumWideJoinAngle
import RepositoryFourierPairedRows
import OriginalLiteralHalfRoots
import FrontMiddleWitnesses
import FrontModulusJoin

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances LongCycles Real Set
open LongCycleBounds LongCycleFinite

/-- A sufficient height at the fractional sample bounds the starting
phase independently of how the contour errors were obtained. -/
theorem medium_wide_start_phase {n k : ℕ} (hn : 1000 ≤ n) (hk : 7 ≤ k)
    (hs : 10*sqrt (k:ℝ) ≤ uniformJoinLog n) :
    principalPhaseX n k (uniformJoinLog n) < ((uniformJoinRank n:ℝ)+1)*π := by
  have hpole : poleAngle (uniformJoinLog n) = uniformJoinAngle n := by
    rw [poleAngle,medium_arctan_uniform_join hn]
    ring
  rw [principalPhaseX,hpole]
  exact medium_uniform_join_phase_from_imag hn (principalLogTilt_im_bound hk hs)

/-- Principal phase signs at a specified sample join to the ordered
original exterior witnesses. -/
theorem original_wide_interlacing_of_signs_before_sample {n k : ℕ} {b : ℝ}
    (hk : 8 ≤ k) (hkn : k ≤ n) (hb : 0 ≤ b) (hm : b^2+π^2 ≤ (n:ℝ)*π^2)
    (hcentered : WideCenteredSigns n k)
    (hjoin : principalPhaseX n k b < ((uniformJoinRank n:ℝ)+1)*π)
    (exterior : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-b) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  let H := uniformJoinRank n
  have hk₂ : 2 ≤ k := by omega
  have hk₇ : 7 ≤ k := by omega
  have hcenter : ((n/2:ℕ):ℝ)*π ≤ principalPhaseX n k 0 := by
    rw [original_principal_phase_at_zero hk₂]
    have hz : 2*((n/2:ℕ):ℝ)≤n := by exact_mod_cast (show 2*(n/2)≤n by omega)
    nlinarith only [mul_le_mul_of_nonneg_right hz pi_pos.le]
  have hcont : ContinuousOn (principalPhaseX n k) (Icc 0 b) := by
    intro x hx
    have h := actual_principalLogTilt_derivative hk₂ x hx.1
    have hphase : ContinuousAt (principalPhaseX n k) x :=
      ((poleAngle_hasDerivAt x).continuousAt.const_mul ((n:ℝ)+1)).sub
        (Complex.continuous_im.continuousAt.comp h.continuousAt)
    exact hphase.continuousWithinAt
  have cells (j : ℕ) {u v : ℝ} (hu : 0≤u) (huv : u<v) (hv : v≤b)
      (hφu : principalPhaseX n k u=((j+1:ℕ):ℝ)*π) (hφv : principalPhaseX n k v=(j:ℝ)*π) :
      ∃ x ∈ Ioo u v, (enumerator n k).eval (-exp (-x))=0 ∧
        0<(-1:ℝ)^(j+1)*(enumerator (n+1) k).eval (-exp (-x)) := by
    have hm' : v^2+π^2≤(n:ℝ)*π^2 := by
      linarith only [pow_le_pow_left₀ (hu.trans huv.le) hv 2,hm]
    obtain ⟨⟨x,hx,h0⟩,hsign⟩ := original_wide_phase_cell_of_signs hk₇ hkn hcentered hu huv hm' hφu hφv
    exact ⟨x,hx,h0,hsign x hx h0⟩
  obtain ⟨z,hz,hmid⟩ := ordered_middle_level_roots ((enumerator n k).eval) ((enumerator (n+1) k).eval)
    (principalPhaseX n k) hb (H+1) (n/2) hcont (original_middle_phase_strictAnti hk₇ hkn b hm)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hjoin) hcenter cells
  obtain ⟨f,hf,hfront⟩ := exterior
  obtain ⟨u,hu,hroots⟩ := join_signed_root_moduli (n:=n) (H:=H) (P:=(enumerator n k).eval)
    (Q:=(enumerator (n+1) k).eval) (exp_pos (-b)) (exp_le_one_iff.mpr (neg_nonpos.mpr hb)) f hf
    hfront
    (fun i => -z i) (fun _ _ h => neg_lt_neg (hz h)) (by
      intro i
      obtain ⟨hi,h0,hs⟩ := hmid i
      exact ⟨by linarith only [hi.2],by linarith only [hi.1],by simpa only [neg_neg] using h0,
        by simpa only [neg_neg] using hs⟩)
  exact original_interlacing_of_literal_half_roots hk₂ hkn u hu hroots

/-- Centered rows and ordered exterior roots join at a sample with the
specified phase and radius margins. -/
theorem original_wide_interlacing_of_centered_before_sample
    {n k : ℕ} {b : ℝ} (hk : 8 ≤ k) (hkn : k ≤ n) (hb : 0 ≤ b)
    (hm : b^2+π^2 ≤ (n:ℝ)*π^2)
    (hjoin : principalPhaseX n k b < ((uniformJoinRank n:ℝ)+1)*π)
    (hcentered : WideCenteredRows n k)
    (exterior : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-b) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) :=
  original_wide_interlacing_of_signs_before_sample hk hkn hb hm
    (wideCenteredSigns_of_centered hcentered) hjoin exterior

/-- Principal phase signs above a verified fractional seam join to the
ordered original exterior witnesses. -/
theorem original_wide_interlacing_of_signs_and_exterior {n k : ℕ} (hn : 1000 ≤ n)
    (hk : 8 ≤ k) (hkn : k ≤ n) (hcentered : WideCenteredSigns n k)
    (hjoin : principalPhaseX n k (uniformJoinLog n) < ((uniformJoinRank n:ℝ)+1)*π)
    (exterior : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-uniformJoinLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  have hb : 0 ≤ uniformJoinLog n :=
    (by positivity : 0 ≤ 2*sqrt (n:ℝ)).trans (medium_uniform_join_geometry hn).2.2.2.1.le
  exact original_wide_interlacing_of_signs_before_sample hk hkn hb
    (medium_uniform_join_radius_sq hn).le hcentered hjoin exterior

/-- Centered-row estimates supply the middle list above the fractional seam.
An ordered exterior list below that seam then yields original interlacing. -/
theorem original_wide_interlacing_of_centered_and_exterior_of_aspect20 {n k : ℕ} (hn : 1000 ≤ n)
    (hk : 8 ≤ k) (hratio : 20*k ≤ n) (hcentered : WideCenteredRows n k)
    (exterior : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-uniformJoinLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  exact original_wide_interlacing_of_signs_and_exterior hn hk (by omega)
    (wideCenteredSigns_of_centered hcentered)
    (medium_wide_start_phase hn (by omega) (medium_uniform_join_height_of_aspect20 hn hratio).le)
    exterior


theorem original_wide_interlacing_of_centered_and_exterior {n k : ℕ} (hn : 1000 ≤ n)
    (hk : 8 ≤ k) (hratio : 25*k ≤ n) (hcentered : WideCenteredRows n k)
    (exterior : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-uniformJoinLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) :=
  original_wide_interlacing_of_centered_and_exterior_of_aspect20 hn hk (by omega) hcentered exterior

/-- At cutoff one hundred and aspect forty-eight the established original
centered bounds supply the middle without a separate hypothesis. -/
theorem original_medium_wide_interlacing_of_exterior {n k : ℕ} (hk : 100 ≤ k)
    (hratio : 48*k ≤ n)
    (exterior : ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-uniformJoinLog n) ∧
      (enumerator n k).eval (-f i) = 0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i)) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_wide_interlacing_of_centered_and_exterior (by omega) (by omega) (by omega) _ exterior
  intro s hs
  have hkpos : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hr : (48:ℝ)*(k:ℝ) ≤ n := by exact_mod_cast hratio
  exact original_wide_centered_rows hk hs ((le_div_iff₀ hkpos).mpr hr)

#check @original_wide_interlacing_of_centered_and_exterior_of_aspect20
#check @original_wide_interlacing_of_centered_and_exterior
#check @original_medium_wide_interlacing_of_exterior
#print axioms medium_wide_start_phase
#print axioms original_wide_interlacing_of_signs_before_sample
#print axioms original_wide_interlacing_of_centered_before_sample
#print axioms original_wide_interlacing_of_signs_and_exterior
#print axioms original_wide_interlacing_of_centered_and_exterior_of_aspect20
#print axioms original_wide_interlacing_of_centered_and_exterior
#print axioms original_medium_wide_interlacing_of_exterior
end RepositoryQuotientAudit

import IntermediateMixedWindows

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real Polynomial Set OpenMathResearch.LongCycleExcedances

/-- Signed windows before the entrance can be positioned jointly. Only the
analytic tail uses individual phase cells. -/
theorem original_interlacing_of_phase_tail {n k e : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (he : 0 < e) (hN : e ≤ n/2) (l₀ u₀ : ℕ → ℝ)
    (front : ∀ i < e-1, 0 < l₀ i ∧
      u₀ i < exp (-angleCoordinate (integerPhaseAngle n e)) ∧
      intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX (i+1) (l₀ i) (u₀ i))
    (ordered : ∀ i j : ℕ, i < j → j < e-1 → u₀ i < l₀ j)
    (tail : ∀ j : ℕ, e ≤ j → j+1 ≤ n/2 →
      ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
        u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
        intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  let I := Fin ((n-2)/2)
  let y (j : ℕ) := exp (-angleCoordinate (integerPhaseAngle n j))
  let P := (enumerator n k).divX
  let Q := (enumerator (n+1) k).divX
  have hn : 0 < n := by omega
  have domain {j : ℕ} (hj : e ≤ j) (hc : j ≤ n/2) :
      integerPhaseAngle n j ∈ Ioc 0 (π/2) := by
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have hjR : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hcR : (2:ℝ)*(j:ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
    constructor
    · unfold integerPhaseAngle
      positivity
    · unfold integerPhaseAngle
      exact (div_le_iff₀ hnR).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hcR pi_pos.le])
  have mono {i j : ℕ} (first : e ≤ i) (ord : i ≤ j) (last : j ≤ n/2) : y i ≤ y j :=
    angular_modulus_strictMonoOn.monotoneOn (domain first (ord.trans last))
      (domain (first.trans ord) last) ((integerPhaseAngle_strictMono hn).monotone ord)
  have below {j : ℕ} (first : e ≤ j) (last : j ≤ n/2) : y j ≤ 1 := by
    have d := domain first last
    have h := angular_modulus_strictMonoOn.monotoneOn d
      (show π/2 ∈ Ioc 0 (π/2) from ⟨by positivity,le_rfl⟩) d.2
    simpa only [y,angleCoordinate,cos_pi_div_two,mul_zero,zero_div,neg_zero,exp_zero] using h
  have localWindow (i : I) : ∃ l u : ℝ, intermediateWindow P Q (i.val+1) l u ∧
      (i.val < e-1 → l = l₀ i.val ∧ u = u₀ i.val) ∧
      (e ≤ i.val+1 → y (i.val+1) < l ∧ u < y (i.val+2)) := by
    by_cases hi : i.val < e-1
    · exact ⟨_,_,(front _ hi).2.2,fun _ => ⟨rfl,rfl⟩,fun h => False.elim (by omega)⟩
    · have hi' := i.isLt
      obtain ⟨l,u,hl,hu,hw⟩ := tail (i.val+1) (by omega) (by omega)
      exact ⟨l,u,hw,fun h => False.elim (hi h),fun _ => ⟨hl,hu⟩⟩
  choose l u win small large using localWindow
  apply original_strict_and_weak_of_half_axis_windows hk hkn l u
  · intro i
    by_cases hi : i.val < e-1
    · rw [(small i hi).1]
      exact (front _ hi).1
    · exact (exp_pos _).trans (large i (by omega)).1
  · intro i
    by_cases hi : i.val < e-1
    · rw [(small i hi).2]
      exact (front _ hi).2.1.trans_le (below le_rfl hN)
    · have hi' := i.isLt
      exact (large i (by omega)).2.trans_le (below (by omega) (by omega))
  · intro i j hij
    have hval : i.val < j.val := hij
    by_cases hj : j.val < e-1
    · have hi := hval.trans hj
      rw [(small i hi).2,(small j hj).1]
      exact ordered _ _ hval hj
    · have hj' := j.isLt
      have hright := (large j (by omega)).1
      by_cases hi : i.val < e-1
      · rw [(small i hi).2]
        exact ((front _ hi).2.1.trans_le (mono le_rfl (by omega) (by omega))).trans hright
      · exact ((large i (by omega)).2.trans_le
          (mono (i:=i.val+2) (j:=j.val+1) (by omega) (by omega) (by omega))).trans hright
  · exact fun i => (win i).1
  · exact fun i => (win i).2.1
  · exact fun i => (win i).2.2
  · exact original_next_center_sign hk hkn

#print axioms original_interlacing_of_phase_tail
end RepositoryQuotientAudit

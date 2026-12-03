import OriginalOccupationInterlacing
import OriginalDeterminantPhaseWindow
import IntermediateAngularMiddle
import OccupationPhysicalEntrance

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleBounds LongCycleFinite Real Set OpenMathResearch.LongCycleExcedances OccupationCertificate

/-- At a retained phase rank it suffices to check the angular floor of
the slab at the left endpoint. The original determinant is then positive
throughout the cell, including the endpoint at the center. -/
theorem original_occupation_phase_window {n k j : ℕ} {s : Slab} (c : SlabCertificate s)
    (hn : 144 ≤ n) (hr : uniformJoinRank n+1 ≤ j) (hc : j+1 ≤ n/2)
    (hK : s.minCutoff ≤ k) (hK' : s.maxCutoff=0 ∨ k ≤ s.maxCutoff)
    (hl : s.lower ≤ (n:ℚ)/k) (hx : (n:ℚ)/k ≤ s.upper)
    (ha : (s.minAngle:ℝ) ≤ (k:ℝ)*sin (integerPhaseAngle n j)) :
    ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
      u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
      intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u := by
  have hn₀ : 0 < n := by omega
  have hmin := c.geometry.2.2.1
  apply original_phase_window_of_determinant hn₀ (by omega) (by omega) hc
  intro θ hθ
  let first := integerPhaseAngle n (uniformJoinRank n+1)
  obtain ⟨hf,hF,hload,_⟩ := intermediate_integer_middle_first_sample hn
  have hleft : first ≤ integerPhaseAngle n j := (integerPhaseAngle_strictMono hn₀).monotone hr
  have hb := integer_phase_cell_in_half_axis hn₀ (by omega : 0 < j) hc hθ
  have hs : 0 < sin first := sin_pos_of_pos_of_lt_pi hf (by linarith only [hF,pi_pos])
  have hsin₁ : sin first ≤ sin θ := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [hf,pi_pos]) hb.2 (hleft.trans hθ.1)
  have hsin₂ : sin (integerPhaseAngle n j) ≤ sin θ := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [hf,hleft,pi_pos]) hb.2 hθ.1
  apply original_occupation_middle c hK hK' hl hx
    (ha.trans (mul_le_mul_of_nonneg_left hsin₂ (Nat.cast_nonneg _))) (hs.trans_le hsin₁)
    (cos_nonneg_of_mem_Icc ⟨by linarith only [hb.1,pi_pos],hb.2⟩)
  exact hload.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsin₁ 2) (Nat.cast_nonneg _))

/-- For a lower size below 1000 the remaining proof obligation consists
exactly of the phase ranks strictly below a certified entrance. -/
theorem original_occupation_interlacing_of_lower_windows {n k e a : ℕ} {s : Slab} (c : SlabCertificate s)
    (hn : 251 ≤ n) (hN : n < 1000) (hk : 8 ≤ k) (hkn : 2*k ≤ n)
    (hK : s.minCutoff ≤ k) (hK' : s.maxCutoff=0 ∨ k ≤ s.maxCutoff)
    (hl : s.lower ≤ (n:ℚ)/k) (hx : (n:ℚ)/k ≤ s.upper) (ha : s.minAngle ≤ a)
    (entrance : occupationEntranceCheck n k e a=true)
    (lower : ∀ j : ℕ, uniformJoinRank n+1 ≤ j → j+1 ≤ n/2 → j < e →
      ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
        u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
        intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_interlacing_of_mixed_phase_cells (by omega) (by omega) (by omega)
    (original_small_intermediate_ordered_exterior hn hN hk hkn)
  intro j hj hc
  by_cases early : j < e
  · exact lower j hj hc early
  · apply original_occupation_phase_window c (by omega) hj hc hK hK' hl hx
    exact (Nat.cast_le.mpr ha).trans (occupation_entrance_sine (by omega) (by omega) (by omega) entrance)

/-- Both rational floors are checked against the same lower sine at the
entrance. This applies at every later cell of the original rows. -/
theorem original_physical_phase_window {n k e j v G : ℕ} {s : Slab} (c : SlabCertificate s)
    (hn : 0 < n) (hj : 0 < j) (he : e ≤ j) (hc : j+1 ≤ n/2)
    (hK : s.minCutoff ≤ k) (hl : s.lower ≤ (n:ℚ)/k) (hx : (n:ℚ)/k ≤ s.upper)
    (check : occupationPhysicalCheck s n k e v G=true) :
    ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
      u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
      intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u := by
  have hm := c.geometry.2.2.1
  apply original_phase_window_of_determinant hn (by omega) hj hc
  intro θ hθ
  have hb := integer_phase_cell_in_half_axis hn hj hc hθ
  exact original_occupation_determinant
    (occupation_physical_instance c.geometry hK hl hx hn he (by omega) hθ.1 hb.2 check) c
    (cos_nonneg_of_mem_Icc ⟨by linarith only [hb.1,pi_pos],hb.2⟩)

/-- Checked exterior roots are available on both sides of size 1000.
A physical entrance leaves only the strictly earlier integer cells. -/
theorem original_interlacing_of_physical_entrance {n k e v G : ℕ} {s : Slab} (c : SlabCertificate s)
    (hn : 251 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (hkn : 2*k ≤ n) (haspect : n ≤ 20*k)
    (hK : s.minCutoff ≤ k) (hl : s.lower ≤ (n:ℚ)/k) (hx : (n:ℚ)/k ≤ s.upper)
    (check : occupationPhysicalCheck s n k e v G=true)
    (lower : ∀ j : ℕ, uniformJoinRank n+1 ≤ j → j+1 ≤ n/2 → j < e →
      ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
        u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
        intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
      WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_interlacing_of_mixed_phase_cells (by omega) (by omega) (by omega)
  · by_cases small : n < 1000
    · exact original_small_intermediate_ordered_exterior hn small hk hkn
    · exact original_intermediate_exterior_roots_from_two (by omega) hN hkn haspect
  · intro j hj hc
    by_cases early : j < e
    · exact lower j hj hc early
    · exact original_physical_phase_window c (by omega) (by omega) (by omega) hc hK hl hx check

#print axioms original_physical_phase_window
#print axioms original_interlacing_of_physical_entrance
#print axioms original_occupation_phase_window
#print axioms original_occupation_interlacing_of_lower_windows
end RepositoryQuotientAudit

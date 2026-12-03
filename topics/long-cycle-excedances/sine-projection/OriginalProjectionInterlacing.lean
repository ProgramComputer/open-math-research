import ProjectionBoxLeaves
import IntermediateAngularMiddle
import IntermediateOrderedExterior
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleFinite Real Set OpenMathResearch.LongCycleExcedances
open private intermediate_cell_geometry from IntermediateAngularMiddle

/-- The determinant on the projected angular region and the original
ordered exterior witnesses give both complete original root lists. -/
theorem original_projection_interlacing_of_box {n k aspect : ℕ} {b : ProjectionBox}
    (hn : 1000 ≤ n) (hN : n < 10000) (hk : 8 ≤ k) (hkn : 2*k ≤ n) (hu : n ≤ 20*k)
    (hl : aspect*k ≤ n) (hx : n < (aspect+1)*k)
    (hfirst : b.first ≤ n) (hlast : n ≤ b.last) (hkLo : b.kLo ≤ k) (hkHi : k ≤ b.kHi)
    (hlo : b.s2Lo = 0) (hheight : ((b.last:ℚ)-1)*(22/7)^2 ≤ ((b.s2Hi:ℚ)/2)^2)
    (hsound : b.Sound aspect) :
    StrictNegativeInterlacing (enumerator n k).divX (enumerator (n+1) k).divX (n-2) ∧
    WeakRealInterlacing (enumerator n k) (enumerator (n+1) k) := by
  apply original_interlacing_of_mixed_phase_cells (by omega) (by omega) (by omega)
    (original_intermediate_exterior_roots_from_two hn hN hkn hu)
  intro j hj hc
  have hn₀ : 0 < n := by omega
  have hj₀ : 0 < j := by omega
  apply original_phase_window_of_determinant hn₀ (by omega) hj₀ hc
  intro θ hθ
  have hleft : integerPhaseAngle n (uniformJoinRank n+1) ≤ θ :=
    ((integerPhaseAngle_strictMono hn₀).monotone hj).trans hθ.1
  obtain ⟨hp,hq,hloadθ⟩ := intermediate_cell_geometry (by omega : 144 ≤ n) hj hc hθ
  have hS := sin_pos_of_pos_of_lt_pi hp (by linarith only [hq,pi_pos])
  have hC := cos_nonneg_of_mem_Icc ⟨by linarith only [hp,pi_pos],hq⟩
  let s := (π/sin θ)*cos θ
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hsq := projection_height_sq_le hS hloadθ
  change s^2+π^2 ≤ (n:ℝ)*π^2 at hsq
  have hn' : (n:ℝ) ≤ b.last := by exact_mod_cast hlast
  have hN₁ : (1:ℝ) ≤ b.last := by exact_mod_cast (show 1 ≤ b.last by omega)
  have hπ : π ≤ (22/7:ℝ) := by linarith only [pi_lt_d6]
  have hπsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi_pos.le hπ 2) (sub_nonneg.mpr hN₁)
  have hh : ((b.last:ℝ)-1)*(22/7)^2 ≤ ((b.s2Hi:ℝ)/2)^2 := by exact_mod_cast hheight
  have hlim := mul_le_mul_of_nonneg_right hn' (sq_nonneg π)
  have hhi : s ≤ (b.s2Hi:ℝ)/2 := le_of_sq_le_sq (by linarith only [hsq,hh,hlim,hπsq]) (by positivity)
  exact hsound hl hx hp hq hleft hloadθ
    ⟨hfirst,hlast,hkLo,hkHi,by simpa only [hlo,Nat.cast_zero,zero_div] using hs,hhi⟩

#print axioms original_projection_interlacing_of_box
end RepositoryQuotientAudit

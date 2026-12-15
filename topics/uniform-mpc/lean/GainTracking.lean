import GainClaim
import GainBellman
import GainStorage
import GainGeometry
import GainSolution

namespace Gain
variable {P W U Y E : Type} [MetricSpace P] [MetricSpace W] [MetricSpace U]
  [MetricSpace Y] [MetricSpace E]

theorem nearest_sq (ι : W → E) (hi : Isometry ι) (x : P × W) (z : P × E)
    (w : W) (hw : nearest ι w z.2) :
    sqGap x (z.1,w) ≤ 4 * error ι x z := by
  have h := sq_tri (ι x.2) z.2 (ι w)
  rw [hi.dist_eq, dist_comm z.2 (ι w)] at h
  simp only [error, sqGap]
  linarith only [h, pow_le_pow_left₀ dist_nonneg (hw x.2) 2, sq_nonneg (dist x.1 z.1)]

theorem nearest_exists [Nonempty W] [CompactSpace W] (ι : W → E)
    (hi : Isometry ι) (z : E) : ∃ w : W, nearest ι w z := by
  have c : Continuous (fun w => dist (ι w) z) := hi.continuous.dist continuous_const
  obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty c.continuousOn
  exact ⟨w,isMinOn_univ_iff.mp hw⟩

theorem tracking : Tracking := by
  intro P W U Y E _ _ _ _ _ _ _ _ _ A ι hi R
  have dp := bellman A.step A.loss A.step_cont A.loss_cont
  obtain ⟨S,hS,high⟩ := A.estimate dp.zero dp.test
  obtain ⟨V,B,a,hB,ha,hv,hb,hd⟩ := A.storage
  have hL := A.hL
  have hhi := A.hhi
  have hlo := A.hlo
  have best (j : ℕ) (x : P × W) :
      ∃ u, value A.step A.loss (j+1) x = A.loss x u + value A.step A.loss j (A.step x u) := by
    obtain ⟨u,hu⟩ := dp.exists_min (j+1) x
    exact ⟨u 0,dp.eq_opt j x u hu⟩
  let M : Model (P × W) U := {
    f := A.step, stage := A.loss, sigma := A.residual, dist := sqGap
    V := value A.step A.loss, W := V, S := S, B := B, a := a
    D := 2*(A.hi/A.lo)+3*A.L, F := 4+4*A.L
    hS := hS, hB := hB, ha := ha, hD := by positivity
    hF := by positivity
    sn := fun _ => sq_nonneg _
    dn := gap_nonneg, symm := gap_symm, tri := gap_tri
    vn := dp.nonneg A.loss_nonneg, wn := hv, upper := high
    storage := hb, dissip := hd, opt := best, test := dp.test
    step := A.growth, comp := A.compare_residual, perturb := A.perturb }
  let R' : Observer := { R with l := R.l/4, hl := div_pos R.hl (by norm_num) }
  obtain ⟨N,C,G,hC,hG,hbound⟩ := uniform M R'
  refine ⟨nearest_exists ι hi, dp.exists_min, N, 4*C, G, by positivity, hG, ?_⟩
  intro n x z w u η O hn hw hu hx hlow hupp ho K
  let e (t : ℕ) := error ι (x t) (z t)
  have en (t : ℕ) : 0 ≤ e t := gap_nonneg _ _
  have h₁ (t : ℕ) : R'.l * (4 * e t) ≤ O t := by
    change R.l/4 * (4 * error ι (x t) (z t)) ≤ O t
    linarith only [hlow t]
  have h₂ (t : ℕ) : O t ≤ R'.h * (4 * e t) := by
    exact (hupp t).trans (mul_le_mul_of_nonneg_left (by
      change e t ≤ 4 * e t
      linarith only [en t]) R.hh.le)
  have h := hbound n x (fun t => ((z t).1, w t)) (fun t => u t 0) (fun t => 4 * e t)
    (fun t => η t ^ 2) O hn hx (fun t => dp.eq_opt _ _ _ (hu t)) (fun _ => sq_nonneg _)
    (fun t => nearest_sq ι hi (x t) (z t) (w t) (hw t)) h₁ h₂ ho K
  refine le_trans ?_ (h.trans ?_)
  · apply Finset.sum_le_sum
    intro t _
    exact add_le_add (le_refl _) (show e t ≤ 4 * e t by linarith only [en t])
  · apply add_le_add _ (le_refl _)
    change C * (A.residual (x 0) + 4 * e 0) ≤ 4 * C * (A.residual (x 0) + e 0)
    linarith only [mul_nonneg hC.le (show 0 ≤ A.residual (x 0) from sq_nonneg _)]

#print axioms tracking

end Gain

import RepositoryFourErrorDeterminant
import IntermediateMixedWindows
import BoundedAngularWitnesses

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleBounds LongCycleFinite Real Polynomial Set OpenMathResearch.LongCycleExcedances

/-- A complete phase cell of positive rank lies in the positive half-axis angular domain. -/
theorem integer_phase_cell_in_half_axis {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hc : j+1 ≤ n/2)
    {θ : ℝ} (hθ : θ ∈ Icc (integerPhaseAngle n j) (integerPhaseAngle n (j+1))) :
    θ ∈ Ioc 0 (π/2) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < integerPhaseAngle n j := by unfold integerPhaseAngle; positivity
  have hb : integerPhaseAngle n (j+1) ≤ π/2 := by
    have hcast : (2:ℝ)*((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(j+1) ≤ n by omega)
    unfold integerPhaseAngle
    apply (div_le_iff₀ hnR).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcast pi_pos.le]
  exact ⟨ha.trans_le hθ.1,hθ.2.trans hb⟩

/-- A positive literal determinant on the closed phase cell gives an original
signed quotient singleton in its interior. The cell uses the lower row size. -/
theorem original_phase_window_of_determinant {n k j : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (hj : 0 < j) (hc : j+1 ≤ n/2)
    (hD : ∀ θ ∈ Icc (integerPhaseAngle n j) (integerPhaseAngle n (j+1)),
      0 < scaledOriginalDeterminant k n θ) :
    ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
      u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
      intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u := by
  let a := integerPhaseAngle n j
  let b := integerPhaseAngle n (j+1)
  let μ (θ : ℝ) := exp (-angleCoordinate θ)
  let P := enumerator n k
  let Q := enumerator (n+1) k
  have hab : a < b := integerPhaseAngle_strictMono hn (Nat.lt_succ_self j)
  have hregion {θ : ℝ} (hθ : θ ∈ Icc a b) : θ ∈ Ioc 0 (π/2) :=
    integer_phase_cell_in_half_axis hn hj hc hθ
  have hsin' {θ : ℝ} (hθ : θ ∈ Icc a b) : 0 < sin θ :=
    sin_pos_of_pos_of_lt_pi (hregion hθ).1 (by linarith only [pi_pos,(hregion hθ).2])
  have hcont : ContinuousOn (fun θ => P.eval (-μ θ)) (Icc a b) := by
    apply P.continuous.comp_continuousOn
    intro θ hθ
    have h : ContinuousAt angleCoordinate θ :=
      continuousAt_const.mul (continuous_cos.continuousAt.div continuous_sin.continuousAt (hsin' hθ).ne')
    exact (continuous_exp.continuousAt.comp h.neg).neg.continuousWithinAt
  have hnorm (m : ℕ) (θ : ℝ) : angularOriginalRow k m θ = angularRowScale m θ * (enumerator m k).eval (-μ θ) :=
    angular_row_normalization m (enumerator m k) θ
  have hsign := determinant_signed_cell hab hn j hcont
    (integerPhaseAngle_level hn j) (integerPhaseAngle_level hn (j+1))
    (fun _ hθ => hsin' hθ) (fun _ hθ => angularRowScale_pos n (hsin' hθ))
    (fun _ hθ => angularRowScale_pos (n+1) (hsin' hθ))
    (Q:=fun θ => Q.eval (-μ θ)) (fun θ hθ => by
      have hp := hD θ hθ
      rw [scaledOriginalDeterminant,hnorm n,hnorm (n+1)] at hp
      exact pos_of_mul_pos_right hp (div_nonneg (Nat.cast_nonneg k) (hsin' hθ).le))
  obtain ⟨θ,hθ,hz⟩ := hsign.1
  have hθ' : θ ∈ Icc a b := ⟨hθ.1.le,hθ.2.le⟩
  have hm : 0 < μ θ := exp_pos _
  have hleft : μ a < μ θ := angular_modulus_strictMonoOn (hregion (left_mem_Icc.mpr hab.le)) (hregion hθ') hθ.1
  have hright : μ θ < μ b := angular_modulus_strictMonoOn (hregion hθ') (hregion (right_mem_Icc.mpr hab.le)) hθ.2
  have heval (m : ℕ) (hm' : 0 < m) :
      (enumerator m k).eval (-μ θ)=(-μ θ)*(enumerator m k).divX.eval (-μ θ) := by
    have h := (Band.actual_general_cycle_row hk hm').trans
      (congrArg (fun R : ℝ[X] => X*R) (generalCycleQuotient_eq_divX m k hm' hk))
    exact (congrArg (fun R : ℝ[X] => R.eval (-μ θ)) h).trans (by simp)
  have hQ := hsign.2 θ hθ hz
  change P.eval (-μ θ)=0 at hz
  change 0<(-1:ℝ)^(j+1)*Q.eval (-μ θ) at hQ
  dsimp only [P] at hz
  dsimp only [Q] at hQ
  rw [heval n hn] at hz
  rw [heval (n+1) (by omega),pow_succ] at hQ
  let v := (enumerator (n+1) k).divX.eval (-μ θ)
  have hprod : 0 < ((-1:ℝ)^j * v)*μ θ := by
    rw [show ((-1:ℝ)^j * v)*μ θ = (-1:ℝ)^j*(-1)*((-μ θ)*v) by ring]
    exact hQ
  have hQ' : 0 < (-1:ℝ)^j*v := pos_of_mul_pos_left hprod hm.le
  exact ⟨μ θ,μ θ,hleft,hright,Or.inl ⟨rfl,(mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hm.ne')⟩,hQ',hQ'⟩

#print axioms integer_phase_cell_in_half_axis
#print axioms original_phase_window_of_determinant
end RepositoryQuotientAudit

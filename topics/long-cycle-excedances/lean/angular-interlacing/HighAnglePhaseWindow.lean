import HighAngleOriginalDeterminant
import IntermediateMixedWindows
import BoundedAngularWitnesses

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open LongCycles LongCycleBounds LongCycleFinite Real Polynomial Set OpenMathResearch.LongCycleExcedances

/-- The actual high-angle determinant supplies a signed reduced-row singleton
in a real angular cell. The phase rank belongs to the lower size. -/
theorem original_high_angle_window {n k j : ℕ} (hk : 13 ≤ k) (hn : 19*k ≤ n)
    (hj : 0 < j) (hc : j+1 ≤ n/2)
    (hload : (5:ℝ)/13 ≤ sin (integerPhaseAngle n j)) :
    ∃ l u : ℝ, exp (-angleCoordinate (integerPhaseAngle n j)) < l ∧
      u < exp (-angleCoordinate (integerPhaseAngle n (j+1))) ∧
      intermediateWindow (enumerator n k).divX (enumerator (n+1) k).divX j l u := by
  have hn' : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  let a := integerPhaseAngle n j
  let b := integerPhaseAngle n (j+1)
  let μ (θ : ℝ) := exp (-angleCoordinate θ)
  let P := enumerator n k
  let Q := enumerator (n+1) k
  have ha : 0 < a := by unfold a integerPhaseAngle; positivity
  have hb : b ≤ π/2 := by
    have hcast : (2:ℝ)*((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(j+1) ≤ n by omega)
    unfold b integerPhaseAngle
    apply (div_le_iff₀ hnR).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcast pi_pos.le]
  have hab : a < b := integerPhaseAngle_strictMono hn' (Nat.lt_succ_self j)
  have hregion {θ : ℝ} (hθ : θ ∈ Icc a b) : θ ∈ Ioc 0 (π/2) := ⟨ha.trans_le hθ.1,hθ.2.trans hb⟩
  have hsin {θ : ℝ} (hθ : θ ∈ Icc a b) : (5:ℝ)/13 ≤ sin θ := by
    have ha' : a ∈ Icc (-(π/2)) (π/2) := ⟨by linarith only [pi_pos,ha],hab.le.trans hb⟩
    have hθ' : θ ∈ Icc (-(π/2)) (π/2) := ⟨ha'.1.trans hθ.1,hθ.2.trans hb⟩
    exact hload.trans (strictMonoOn_sin.monotoneOn ha' hθ' hθ.1)
  have hsin' {θ : ℝ} (hθ : θ ∈ Icc a b) : 0 < sin θ := by linarith only [hsin hθ]
  have hcos {θ : ℝ} (hθ : θ ∈ Icc a b) : 0 ≤ cos θ :=
    cos_nonneg_of_mem_Icc ⟨by linarith only [pi_pos,(hregion hθ).1],(hregion hθ).2⟩
  have hcont : ContinuousOn (fun θ => P.eval (-μ θ)) (Icc a b) := by
    apply P.continuous.comp_continuousOn
    intro θ hθ
    have h : ContinuousAt angleCoordinate θ :=
      continuousAt_const.mul (continuous_cos.continuousAt.div continuous_sin.continuousAt (hsin' hθ).ne')
    exact (continuous_exp.continuousAt.comp h.neg).neg.continuousWithinAt
  have hnorm (m : ℕ) (θ : ℝ) : angularOriginalRow k m θ = angularRowScale m θ * (enumerator m k).eval (-μ θ) :=
    angular_row_normalization m (enumerator m k) θ
  have hsign := determinant_signed_cell hab hn' j hcont
    (integerPhaseAngle_level hn' j) (integerPhaseAngle_level hn' (j+1))
    (fun _ hθ => hsin' hθ) (fun _ hθ => angularRowScale_pos n (hsin' hθ))
    (fun _ hθ => angularRowScale_pos (n+1) (hsin' hθ))
    (Q:=fun θ => Q.eval (-μ θ)) (fun θ hθ => by
      have hp := (by norm_num : (0:ℝ) < 1/20).trans (original_high_angle_determinant hk hn (hsin hθ) (hcos hθ))
      rw [scaledOriginalDeterminant,hnorm n,hnorm (n+1)] at hp
      exact pos_of_mul_pos_right hp (div_nonneg (Nat.cast_nonneg k) (hsin' hθ).le))
  obtain ⟨θ,hθ,hz⟩ := hsign.1
  have hθ' : θ ∈ Icc a b := ⟨hθ.1.le,hθ.2.le⟩
  have hm : 0 < μ θ := exp_pos _
  have hleft : μ a < μ θ := angular_modulus_strictMonoOn (hregion (left_mem_Icc.mpr hab.le)) (hregion hθ') hθ.1
  have hright : μ θ < μ b := angular_modulus_strictMonoOn (hregion hθ') (hregion (right_mem_Icc.mpr hab.le)) hθ.2
  have heval (m : ℕ) (hm' : 0 < m) :
      (enumerator m k).eval (-μ θ)=(-μ θ)*(enumerator m k).divX.eval (-μ θ) := by
    have h := (Band.actual_general_cycle_row (by omega : 2 ≤ k) hm').trans
      (congrArg (fun R : ℝ[X] => X*R) (generalCycleQuotient_eq_divX m k hm' (by omega)))
    exact (congrArg (fun R : ℝ[X] => R.eval (-μ θ)) h).trans (by simp)
  have hQ := hsign.2 θ hθ hz
  change P.eval (-μ θ)=0 at hz
  change 0<(-1:ℝ)^(j+1)*Q.eval (-μ θ) at hQ
  dsimp only [P] at hz
  dsimp only [Q] at hQ
  rw [heval n hn'] at hz
  rw [heval (n+1) (by omega),pow_succ] at hQ
  let v := (enumerator (n+1) k).divX.eval (-μ θ)
  have hprod : 0 < ((-1:ℝ)^j * v)*μ θ := by
    rw [show ((-1:ℝ)^j * v)*μ θ = (-1:ℝ)^j*(-1)*((-μ θ)*v) by ring]
    exact hQ
  have hQ' : 0 < (-1:ℝ)^j*v := pos_of_mul_pos_right hprod hm.le
  exact ⟨μ θ,μ θ,hleft,hright,Or.inl ⟨rfl,(mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hm.ne')⟩,hQ',hQ'⟩

#print axioms original_high_angle_window
end RepositoryQuotientAudit

import BoundedAngularWitnesses
import IntermediateIntegerSeam

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Set Real Polynomial

private theorem intermediate_first_angle (n : ℕ) :
    integerPhaseAngle n (uniformJoinRank n+1) = exteriorIntegerSeamAngle n := by
  simp only [integerPhaseAngle,exteriorIntegerSeamAngle,Nat.cast_add,Nat.cast_one]

/-- The first integer grid sample lies in the strict middle sine band. -/
theorem intermediate_integer_middle_first_sample {n : ℕ} (hn : 144 ≤ n) :
    let θ := integerPhaseAngle n (uniformJoinRank n+1)
    0 < θ ∧ θ < π/2 ∧ 6/5 < (n:ℝ)*sin θ^2 ∧
      exp (-exteriorIntegerSeamLog n) = exp (-angleCoordinate θ) := by
  dsimp only
  rw [intermediate_first_angle]
  obtain ⟨hpos,hsmall,hband,_⟩ := intermediate_integer_seam_geometry hn
  exact ⟨hpos,by linarith only [hsmall,pi_gt_three],hband,
    congrArg (fun x => exp (-x)) (exterior_integer_seam_log_eq_angleCoordinate n)⟩

private theorem intermediate_cell_geometry {n j : ℕ} (hn : 144 ≤ n)
    (hj : uniformJoinRank n+1 ≤ j) (hc : j+1 ≤ n/2) {θ : ℝ}
    (hx : θ ∈ Icc (integerPhaseAngle n j) (integerPhaseAngle n (j+1))) :
    0 < θ ∧ θ ≤ π/2 ∧ 6/5 ≤ (n:ℝ)*sin θ^2 := by
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hleft : exteriorIntegerSeamAngle n ≤ θ := by
    rw [←intermediate_first_angle]
    exact ((integerPhaseAngle_strictMono hn0).monotone hj).trans hx.1
  have hright : θ ≤ π/2 := by
    apply hx.2.trans
    have hjR : (2:ℝ)*((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(j+1) ≤ n by omega)
    unfold integerPhaseAngle
    apply (div_le_iff₀ hnR).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hjR pi_pos.le]
  obtain ⟨hpos,hsmall,hband,_⟩ := intermediate_integer_seam_geometry hn
  have hsin : sin (exteriorIntegerSeamAngle n) ≤ sin θ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hpos,pi_pos]) hright hleft
  have hs : 0 ≤ sin (exteriorIntegerSeamAngle n) :=
    (sin_pos_of_pos_of_lt_pi hpos (by linarith only [hsmall,pi_gt_three])).le
  refine ⟨hpos.trans_le hleft,hright,?_⟩
  exact hband.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsin 2)
    (Nat.cast_nonneg n))

/-- Positivity of the normalized consecutive-row determinant yields the
ordered strict middle witnesses on the intermediate integer grid. -/
theorem intermediate_determinant_middle_witnesses {n k : ℕ} (hn : 144 ≤ n)
    (P Q : ℝ[X])
    (hD : ∀ θ : ℝ, 0<sin θ → 0≤cos θ → 6/5≤(n:ℝ)*sin θ^2 →
      let x := -exp (-angleCoordinate θ)
      0 < (k:ℝ)/sin θ*(sin ((n:ℝ)*θ+θ)*(angularRowScale n θ*P.eval x) -
        sin ((n:ℝ)*θ)*(angularRowScale (n+1) θ*Q.eval x))) :
    ∃ u : Fin (n/2-(uniformJoinRank n+1)) → ℝ, StrictMono u ∧
      ∀ i, exp (-exteriorIntegerSeamLog n)<u i ∧ u i<1 ∧ P.eval (-u i)=0 ∧
        0<(-1:ℝ)^(uniformJoinRank n+1+i.val+1)*Q.eval (-u i) := by
  have hn0 : 0 < n := by omega
  let μ := fun θ : ℝ => exp (-angleCoordinate θ)
  obtain ⟨hstart,_,_,hseam⟩ := intermediate_integer_middle_first_sample hn
  apply ordered_angular_cell_moduli n (uniformJoinRank n) hn0
    (P:=P.eval) (Q:=Q.eval) (μ:=μ) angular_modulus_strictMonoOn (by simp [μ,angleCoordinate]) hseam.le hstart
  intro j hj hc
  let a := integerPhaseAngle n j
  let b := integerPhaseAngle n (j+1)
  have hab : a<b := integerPhaseAngle_strictMono hn0 (Nat.lt_succ_self j)
  have geom {θ : ℝ} (hx : θ ∈ Icc a b) :
      0<sin θ ∧ 0≤cos θ ∧ 6/5≤(n:ℝ)*sin θ^2 := by
    obtain ⟨hp,hh,hs⟩ := intermediate_cell_geometry hn hj hc hx
    exact ⟨sin_pos_of_pos_of_lt_pi hp (by linarith only [hh,pi_pos]),
      cos_nonneg_of_mem_Icc ⟨by linarith only [hp,pi_pos],hh⟩,hs⟩
  have hcont : ContinuousOn (fun θ : ℝ => P.eval (-μ θ)) (Icc a b) := by
    apply P.continuous.comp_continuousOn
    intro θ hx
    have hs := (geom hx).1
    have hangle : ContinuousAt angleCoordinate θ := continuousAt_const.mul
      (continuous_cos.continuousAt.div continuous_sin.continuousAt hs.ne')
    exact (continuous_exp.continuousAt.comp hangle.neg).neg.continuousWithinAt
  have h := determinant_signed_cell hab hn0 j hcont
    (integerPhaseAngle_level hn0 j) (integerPhaseAngle_level hn0 (j+1))
    (fun _ hx => (geom hx).1)
    (V:=angularRowScale n) (W:=angularRowScale (n+1)) (Q:=fun θ => Q.eval (-μ θ))
    (fun _ hx => angularRowScale_pos n (geom hx).1)
    (fun _ hx => angularRowScale_pos (n+1) (geom hx).1)
    (fun θ hx => pos_of_mul_pos_right (hD θ (geom hx).1 (geom hx).2.1 (geom hx).2.2)
      (div_nonneg (Nat.cast_nonneg k) (geom hx).1.le))
  obtain ⟨θ,hθ,hz⟩ := h.1
  exact ⟨θ,hθ,hz,h.2 θ hθ hz⟩

#print axioms intermediate_integer_middle_first_sample
#print axioms intermediate_determinant_middle_witnesses
end OpenMathResearch.LongCycleExcedances

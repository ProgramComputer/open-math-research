import RepositoryWideResidues
import LiteralMinorSums

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances Finset Real Set

open private poisson_series_summable from WideVerticalTransport
open private verticalArgument_odd_pole from RepositoryWideResidues

private theorem summed_mode_distance {m : ℕ} {x l u C : ℝ}
    (hx : 0 < x) (hlu : l ≤ u)
    (hseg : ∀ v ∈ Icc l u, ‖verticalArgument x v‖^m ≤ x^m*C) :
    ‖∑' i : ℕ, (verticalMode m (i+1) x u - verticalMode m (i+1) x l)‖ ≤
      C*(∑' i : ℕ, poissonTerm m (x*(i+1:ℕ)))*(u-l) := by
  let f (i : ℕ) := poissonTerm m (x*(i+1:ℕ))
  let d (i : ℕ) := verticalMode m (i+1) x u - verticalMode m (i+1) x l
  have hb (i : ℕ) : ‖d i‖ ≤ C*f i*(u-l) := by
    simpa only [f,d,mul_comm x] using
      vertical_mode_transport m (i+1) (Nat.succ_pos _) hx.le hlu hseg
  have hs : Summable f := poisson_series_summable m hx
  have hm : Summable fun i => C*f i*(u-l) := (hs.mul_left C).mul_right (u-l)
  have hd := Summable.of_nonneg_of_le (fun i => norm_nonneg (d i)) hb hm
  have he := (norm_tsum_le_tsum_norm hd).trans (hd.tsum_le_tsum hb hm)
  rw [tsum_mul_right,tsum_mul_left] at he
  exact he

/-- Literal log-numerator chord with an arbitrary natural-power majorant at
the actual pole. -/
theorem intermediate_minor_log_chord {k i : ℕ} {x C : ℝ} (hx : 0 < x)
    (hpower : (‖coherentPole x ((i+1:ℕ):ℤ)‖/x)^(k-1) ≤ C) :
    let p := 3+2*i
    let L := wideLogNumerator k x
    ‖L (coherentPole x ((i+1:ℕ):ℤ))-L (coherentPole x 0)‖ ≤
      π*((p:ℝ)-1)*(∑' a : ℕ, poissonTerm (k-1) (x*(a+1:ℕ)))*C := by
  intro p L
  let j : ℤ := ((i+1:ℕ):ℤ)
  let y : ℝ := (2*(j:ℝ)+1)*π
  let R := ‖coherentPole x j‖
  have hy : π ≤ y := by
    dsimp only [y,j]
    push_cast
    nlinarith only [pi_pos,Nat.cast_nonneg (α:=ℝ) i,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) pi_pos.le]
  have hL : verticalArgument x π = coherentPole x 0 := by
    simpa only [Int.cast_zero,mul_zero,zero_add,one_mul] using verticalArgument_odd_pole x 0
  have hU : verticalArgument x y = coherentPole x j := verticalArgument_odd_pole x j
  have hR : R^(k-1) ≤ x^(k-1)*C := by
    rw [div_pow] at hpower
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos hx _)).mp hpower
  have hw : ‖coherentPole x 0‖ ≤ R := principal_radius_le_minor x i
  have hseg (v : ℝ) (hv : v ∈ Icc π y) :
      ‖verticalArgument x v‖^(k-1) ≤ x^(k-1)*C :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (segment_in_radius (hL.symm ▸ hw) (hU.symm ▸ (le_refl R)) v hv) _).trans hR
  let t : ℂ := ((-Real.exp (-x):ℝ):ℂ)
  let g (d : ℕ) : ℂ := (cutoffLogCoefficient k (-Real.exp (-x)) d : ℂ)
  have hc (a : ℕ) (ha : a ∈ range (k-1)) :
      HasSum (fun i : ℕ => t^(i+1)*((i+1:ℕ):ℂ)^a)
        (-g (a+1)*((a+1).factorial:ℂ)) := by
    have hak : a+1 < k := by have := mem_range.mp ha; omega
    have h := cutoffLogCoefficient_hasSum (d := a+1) (Nat.succ_pos a) hak hx
    rw [show a+1-1 = a by omega] at h
    exact h
  have hd := log_difference_from_modes (k-1) g x π y t
    (hU.symm ▸ coherentPole_exp_neg x j) (hL.symm ▸ coherentPole_exp_neg x 0) hc
  have hdistance := summed_mode_distance hx hy hseg
  rw [←norm_neg,←hd] at hdistance
  rw [hL,hU] at hdistance
  have hy' : y-π = π*((p:ℝ)-1) := by
    dsimp only [y,j,p]
    push_cast
    ring
  rw [hy'] at hdistance
  exact hdistance.trans_eq (by ring)

#print axioms intermediate_minor_log_chord
end RepositoryQuotientAudit

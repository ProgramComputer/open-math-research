import LowerAspect13MinorArithmetic
import RepositoryIntermediateWideMinorSums
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances OpenMathResearch.IntermediateMinorPoles
open Real Finset

open private poisson_peak_stirling poisson_geom_mesh taylor_real_bounds from IntermediateMinorDensity
open private odd_pole_norm_square from RepositoryWideResidues
open private support_bound height_size from IntermediateMinorGeometry

private theorem lower_mesh_le {b : Box} {k : ℕ} {s : ℝ}
    (hb : b.Admissible) (hbox : b.Contains k s) :
    (∑' i : ℕ, poissonTerm (k-1) (s*(i+1:ℕ))) ≤ (b.lowerMesh:ℝ) := by
  obtain ⟨hK₀,_,_,hs₀,_,_⟩ := hb
  obtain ⟨hkl,_,hsl,_⟩ := hbox
  have hsL : (0:ℝ) < b.lo := Nat.cast_pos.mpr (by omega)
  have hs : 0 < s := hsL.trans_le hsl
  let u := Nat.sqrt (16*(b.kLo-1))
  have hu₀ : (0:ℝ) < (u:ℝ)/4 := by
    have h : 0 < u := Nat.sqrt_pos.mpr (by omega)
    exact div_pos (Nat.cast_pos.mpr h) (by norm_num)
  have hsq : (u:ℝ)^2 ≤ 16*((b.kLo-1:ℕ):ℝ) := by
    exact_mod_cast Nat.sqrt_le' (16*(b.kLo-1))
  have hk₀ : ((b.kLo-1:ℕ):ℝ) ≤ ((k-1:ℕ):ℝ) := by
    exact_mod_cast (Nat.sub_le_sub_right hkl 1)
  have hroot : (u:ℝ)/4 ≤ √((k-1:ℕ):ℝ) :=
    (le_sqrt hu₀.le (Nat.cast_nonneg _)).mpr (by rw [div_pow]; linarith)
  unfold Box.lowerMesh
  push_cast
  have h := gamma_mesh_peak (show 1 ≤ k-1 by omega) hs
  simp only [Nat.cast_add_one] at h
  apply h.trans
  exact add_le_add (one_div_le_one_div_of_le hsL hsl)
    ((poisson_peak_stirling (by omega : 0 < k-1)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hroot (by norm_num))))

private theorem lower_density_le {b : Box} {k : ℕ} {s : ℝ}
    (hb : b.Admissible) (hbox : b.Contains k s) :
    (∑' i : ℕ, poissonTerm (k-1) (s*(i+1:ℕ))) ≤ (b.lowerDensity:ℝ) := by
  unfold Box.lowerDensity
  split_ifs with hdecay
  · rw [Rat.cast_min]
    refine le_min (lower_mesh_le hb hbox) ?_
    obtain ⟨_,hk,hslo,_⟩ := hbox
    have hs : 0 ≤ s := (Nat.cast_nonneg b.lo).trans hslo
    have hd : 0 < (b.decay:ℝ) := (Rat.cast_pos (K:=ℝ)).mpr hdecay
    have hgap : (b.decay:ℝ) ≤ s/2-(7/10)*((k-1:ℕ):ℝ) := by
      unfold Box.decay
      push_cast
      have hk' : ((k-1:ℕ):ℝ) ≤ ((b.kHi-1:ℕ):ℝ) := by
        exact_mod_cast (Nat.sub_le_sub_right hk 1)
      linarith only [hslo,hk']
    obtain ⟨ht₀,ht⟩ := taylor_real_bounds hd
    apply (poisson_geom_mesh (k-1) hs hd hgap).trans
    rw [Rat.cast_div,Rat.cast_one]
    exact one_div_le_one_div_of_le ht₀ ht
  · exact lower_mesh_le hb hbox

/-- An enclosed lower-size minor pole has one of five possible positive
labels. This uses both the middle phase constraint and the upper aspect. -/
theorem lower_aspect13_minor_label {n k i : ℕ} {s r W : ℝ}
    (hk : 13 ≤ k) (hu : n ≤ 20*k) (hr : 0 < r) (hW : 0 < W)
    (hrsq : r^2=s^2+π^2) (hWsq : W^2=s^2+(((3+2*i:ℕ):ℝ)*π)^2)
    (hcap : W ≤ (1+3/(k:ℝ))*r) (hmid : 1 ≤ (n:ℝ)*(π/r)^2) : i < 5 := by
  let p := 3+2*i
  have hsize := height_size hr hrsq hmid
  have hnorm : 1+(s/π)^2 ≤ (n:ℝ) := by
    rw [div_pow,show 1+s^2/π^2 = (s^2+π^2)/π^2 by field_simp [pi_ne_zero]; ring]
    exact (div_le_iff₀ (sq_pos_of_pos pi_pos)).mpr (by linarith only [hsize])
  have hsup := support_bound (p:=p) (show 0 < k by omega) hW hrsq hWsq hcap
  have hK : (13:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by positivity
  have hf : 6/(k:ℝ)+9/(k:ℝ)^2 ≤ 7/(k:ℝ) := by
    field_simp [hk₀.ne']
    linarith only [hK]
  have hU : (n:ℝ) ≤ 20*(k:ℝ) := by exact_mod_cast hu
  have hbound : (p:ℝ)^2-1 ≤ 140 := calc
    _ ≤ (6/(k:ℝ)+9/(k:ℝ)^2)*(1+(s/π)^2) := hsup
    _ ≤ (7/(k:ℝ))*(20*(k:ℝ)) := mul_le_mul hf (hnorm.trans hU) (by positivity) (by positivity)
    _ = _ := by field_simp; norm_num
  by_contra! h
  have hp : (13:ℝ) ≤ p := by exact_mod_cast (show 13 ≤ p by dsimp only [p]; omega)
  nlinarith only [hbound,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13) hp 2]

theorem minor_exp_cap_at {sizeFloor aspect labels : ℕ} {b : Box} {i : ℕ} (hi : i < labels)
    (h : Box.checksAt sizeFloor aspect labels b = true) (hs : b.possiblyEnclosed i) :
    exp (b.logRatioAt (3+2*i) sizeFloor aspect:ℝ) ≤ (b.minorCapAt i sizeFloor aspect:ℝ) := by
  let q := -b.logRatioAt (3+2*i) sizeFloor aspect
  have hq : 0 < (q:ℝ) := by
    change 0 < ((-b.logRatioAt (3+2*i) sizeFloor aspect:ℚ):ℝ)
    rw [Rat.cast_neg]
    exact neg_pos.mpr ((Rat.cast_lt_zero (K:=ℝ)).mpr (Box.neg_of_checkAt h hi hs))
  have he : (Box.lowerTaylor q:ℝ) = ∑ j ∈ range 16, (q:ℝ)^(j+1)/((j+1).factorial:ℝ) := by
    simp [Box.lowerTaylor]
  have hpositive : 0 ≤ (Box.lowerTaylor q:ℝ) := by
    rw [he]
    positivity
  have ht := sum_le_exp_of_nonneg hq.le 17
  rw [show (17:ℕ)=16+1 by decide,sum_range_succ'] at ht
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at ht
  have hupper : 1+(Box.lowerTaylor q:ℝ) ≤ exp (q:ℝ) := by
    rw [he]
    linarith only [ht]
  unfold Box.minorCapAt
  rw [if_pos hs,Rat.cast_div,Rat.cast_add,Rat.cast_one]
  have hq' : (b.logRatioAt (3+2*i) sizeFloor aspect:ℝ) = -(q:ℝ) := by simp [q]
  rw [hq',exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by positivity) hupper

theorem minor_ratio_at {n k i sizeFloor aspect labels : ℕ} {b : Box}
    (hn : sizeFloor ≤ n) (ha : aspect*k ≤ n) (hi : i < labels) (hb : b.Admissible)
    {s : ℝ} (hs : 0 < s) (hbox : b.Contains k s) (hcheck : Box.checksAt sizeFloor aspect labels b = true)
    (hcap : ‖coherentPole s ((i+1:ℕ):ℤ)‖ ≤ (1+3/(k:ℝ))*‖coherentPole s 0‖)
    (hsine : 1 ≤ (n:ℝ)*(π/‖coherentPole s 0‖)^2) :
    let p := coherentPole s 0
    let w := coherentPole s ((i+1:ℕ):ℤ)
    let T := seriesValue (coherentTilt k (-exp (-s)))
    (‖p‖/‖w‖)^n * ‖T w/T p‖ ≤ (b.minorCapAt i sizeFloor aspect:ℝ) := by
  intro principal pole T
  let r := ‖principal‖
  let W := ‖pole‖
  let p := 3+2*i
  have hrsq : r^2 = s^2+π^2 := by
    dsimp only [r,principal]
    simp [odd_pole_norm_square]
  have hWsq : W^2 = s^2+((p:ℝ)*π)^2 := by
    dsimp only [W,pole,p]
    rw [odd_pole_norm_square]
    push_cast
    ring
  have hr : 0 < r := by nlinarith [norm_nonneg principal,sq_nonneg s,sq_pos_of_pos pi_pos]
  have hW : 0 < W := hr.trans_le (principal_radius_le_minor s i)
  have hsQ : b.possiblyEnclosed i := by
    unfold Box.possiblyEnclosed
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [Rat.cast_sub,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one] using
      box_support hb hbox hW hrsq hWsq hcap
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hsize := box_size_at hn ha hbox hr hrsq hsine
  have radial := box_radial_at (sizeFloor := sizeFloor) (aspect := aspect) hp hs.le hr hW hrsq hWsq hbox.2.2.2 hsize
  let C := (1+(b.verticalSq p:ℝ))^(b.kHi/2)
  have hC := box_vertical hb hbox hW hrsq hWsq hcap
  have hC₀ : 0 ≤ C := (pow_nonneg (div_nonneg hW.le hs.le) _).trans hC
  let D := ∑' a : ℕ, poissonTerm (k-1) (s*(a+1:ℕ))
  have hD₀ : 0 ≤ D := by unfold D; apply tsum_nonneg; intro i; unfold poissonTerm; positivity
  have hD : D ≤ (b.lowerDensity:ℝ) := lower_density_le hb hbox
  have hπ : π ≤ (22/7:ℝ) := by linarith only [pi_lt_d6]
  have hp₀ : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp)
  have hch := intermediate_minor_log_chord (k:=k) (i:=i) hs hC
  have hdom : ‖wideLogNumerator k s pole-wideLogNumerator k s principal‖ ≤ (b.lowerChord p:ℝ) := by
    have hbase : ‖wideLogNumerator k s pole-wideLogNumerator k s principal‖ ≤
        π*((p:ℝ)-1)*D*C := hch
    have hcast : (b.lowerChord p:ℝ) = (22/7:ℝ)*((p:ℝ)-1)*(b.lowerDensity:ℝ)*C := by
      unfold Box.lowerChord Box.upperPi C
      push_cast
      rfl
    apply hbase.trans
    rw [hcast]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hπ hp₀) hD hD₀ (by positivity)) hC₀
  have hk : 2 ≤ k := by have := hb.1; have := hbox.1; omega
  have hval (w : ℂ) : T w = Complex.exp (wideLogNumerator k s w) :=
    seriesValue_original_coherentTilt hk _ _
  have htilt : ‖T pole/T principal‖ ≤ exp (b.lowerChord p:ℝ) := by
    rw [hval,hval,←Complex.exp_sub,Complex.norm_exp]
    exact exp_le_exp.mpr ((Complex.re_le_norm _).trans hdom)
  apply (mul_le_mul radial htilt (norm_nonneg _) (exp_pos _).le).trans
  rw [←exp_add]
  refine (le_of_eq ?_).trans (minor_exp_cap_at hi hcheck hsQ)
  unfold Box.logRatioAt
  push_cast
  congr 1
  ring

theorem lower_aspect13_minor_ratio {n k i : ℕ} {b : Box}
    (hn : 251 ≤ n) (ha : 13*k ≤ n) (hi : i < 5) (hb : b.Admissible)
    {s : ℝ} (hs : 0 < s) (hbox : b.Contains k s) (hcheck : b.lowerChecks = true)
    (hcap : ‖coherentPole s ((i+1:ℕ):ℤ)‖ ≤ (1+3/(k:ℝ))*‖coherentPole s 0‖)
    (hsine : 1 ≤ (n:ℝ)*(π/‖coherentPole s 0‖)^2) :
    let p := coherentPole s 0
    let w := coherentPole s ((i+1:ℕ):ℤ)
    let T := seriesValue (coherentTilt k (-exp (-s)))
    (‖p‖/‖w‖)^n * ‖T w/T p‖ ≤ (b.minorCap i:ℝ) :=
  minor_ratio_at hn ha hi hb hs hbox hcheck hcap hsine

#print axioms minor_ratio_at
#print axioms lower_aspect13_minor_label
#print axioms lower_aspect13_minor_ratio
end RepositoryQuotientAudit

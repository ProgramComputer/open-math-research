import ProjectionPartition
import ProjectionBoxGeometry
import UnshiftedPhase
import OriginalOccupationDeterminant

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real OpenMathResearch.LongCycleExcedances OccupationCertificate

/-- The unshifted height and the angle satisfy the principal radius identity,
including the closed endpoint at the center. -/
theorem projection_sine_sq_eq {θ : ℝ} (hS : 0 < sin θ) :
    let s := (π/sin θ)*cos θ
    sin θ^2 = π^2/(s^2+π^2) := by
  intro s
  apply (eq_div_iff (by positivity : s^2+π^2 ≠ 0)).mpr
  have hprod : s*sin θ = π*cos θ := by
    dsimp only [s]
    field_simp [hS.ne']
  calc
    _ = (s*sin θ)^2+π^2*sin θ^2 := by ring
    _ = π^2*(sin θ^2+cos θ^2) := by rw [hprod]; ring
    _ = π^2 := by rw [sin_sq_add_cos_sq,mul_one]

theorem projection_height_sq_le {n : ℕ} {θ : ℝ} (hS : 0 < sin θ)
    (hload : (6/5:ℝ) ≤ (n:ℝ)*sin θ^2) :
    let s := (π/sin θ)*cos θ
    s^2+π^2 ≤ (n:ℝ)*π^2 := by
  intro s
  have he := projection_sine_sq_eq hS
  change sin θ^2 = π^2/(s^2+π^2) at he
  have hm : (1:ℝ) ≤ (n:ℝ)*sin θ^2 := by linarith only [hload]
  rw [he,←mul_div_assoc] at hm
  exact (one_le_div (by positivity)).mp hm

namespace ProjectionBox

def sineFloor (b : ProjectionBox) : ℚ :=
  (157/50)^2 / (((b.s2Hi:ℚ)/2)^2+(157/50)^2)

private theorem sineFloor_nonneg (b : ProjectionBox) : 0 ≤ (b.sineFloor:ℝ) := by
  unfold sineFloor
  push_cast
  positivity

theorem sineFloor_le {b : ProjectionBox} {θ : ℝ} (hp : 0 < θ) (hq : θ ≤ π/2)
    (hhi : (π/sin θ)*cos θ ≤ (b.s2Hi:ℝ)/2) : (b.sineFloor:ℝ) ≤ sin θ^2 := by
  have hS := sin_pos_of_pos_of_lt_pi hp (by linarith only [hq,pi_pos])
  have hC := cos_nonneg_of_mem_Icc ⟨by linarith only [hp,pi_pos],hq⟩
  let s := (π/sin θ)*cos θ
  let H := (b.s2Hi:ℝ)/2
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hheight : s^2 ≤ H^2 := pow_le_pow_left₀ hs hhi 2
  have hπ : (157/50:ℝ) ≤ π := by linarith only [pi_gt_d2]
  have hπ₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 157/50) hπ 2
  have hr := projection_sine_sq_eq hS
  change sin θ^2 = π^2/(s^2+π^2) at hr
  unfold sineFloor
  push_cast
  change (157/50:ℝ)^2/(H^2+(157/50:ℝ)^2) ≤ _
  rw [hr]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul hπ₂ hheight (sq_nonneg _) (sq_nonneg _)
  nlinarith only [h]

/-- The phase load excludes heights whose squared lower endpoint is too large. -/
theorem sound_empty_phase {b : ProjectionBox} {aspect : ℕ}
    (hc : ((b.last:ℚ)-1)*(22/7)^2 < ((b.s2Lo:ℚ)/2)^2) : b.Sound aspect := by
  intro n k θ _ _ hp hq _ hload hb
  have hS := sin_pos_of_pos_of_lt_pi hp (by linarith only [hq,pi_pos])
  have hC := cos_nonneg_of_mem_Icc ⟨by linarith only [hp,pi_pos],hq⟩
  let s := (π/sin θ)*cos θ
  have hcap := projection_height_sq_le hS hload
  change s^2+π^2 ≤ (n:ℝ)*π^2 at hcap
  have hL : 0 ≤ (b.s2Lo:ℝ)/2 := by positivity
  have hlow : ((b.s2Lo:ℝ)/2)^2 ≤ s^2 := pow_le_pow_left₀ hL hb.2.2.2.2.1 2
  have hn : (n:ℝ) ≤ b.last := by exact_mod_cast hb.2.1
  have hLast : (1:ℝ) ≤ b.last := by
    have hn₀ : 0 < n := by
      by_contra! hz
      have e : n = 0 := by omega
      norm_num [e] at hload
    exact_mod_cast (show 1 ≤ b.last by have := hb.2.1; omega)
  have hπ : π ≤ (22/7:ℝ) := by linarith only [pi_lt_d6]
  have hmax := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi_pos.le hπ 2) (sub_nonneg.mpr hLast)
  have hh : ((b.last:ℝ)-1)*(22/7)^2 < ((b.s2Lo:ℝ)/2)^2 := by exact_mod_cast hc
  have hn' := mul_le_mul_of_nonneg_right hn (sq_nonneg π)
  linarith only [hcap,hlow,hmax,hh,hn']

/-- An angular site at or beyond the first sampled rank cannot have height
above the rational first-rank limit of the box. -/
theorem sound_before_middle {b : ProjectionBox} {aspect r : ℕ}
    (hr : 400*r^2 ≤ 49*b.first) (hc : 2*b.last < b.s2Lo*(r+1)) : b.Sound aspect := by
  intro n k θ _ _ hp hq hf hload hb
  have hn : 0 < n := by
    by_contra! hz
    have e : n = 0 := by omega
    norm_num [e] at hload
  have hlo : 0 < b.s2Lo := by
    by_contra! hn
    have e : b.s2Lo = 0 := by omega
    simp [e] at hc
  let s := (π/sin θ)*cos θ
  have hs : 0 < s := (by positivity : 0 < (b.s2Lo:ℝ)/2).trans_le hb.2.2.2.2.1
  have hhalf : θ < π/2 := by
    refine lt_of_le_of_ne hq ?_
    intro e
    simp [s,e] at hs
  have hcot := (unshifted_coordinate hp hhalf).2.2
  change θ ≤ π/s at hcot
  exact (projection_height_exclusion hn hb.2.1 hs (projection_first_rank_lower hb.1 hr)
    (by simpa only [integerPhaseAngle] using hf) hcot hb.2.2.2.2.1 hc).elim

/-- The two rational sine floors apply an occupation certificate directly to
both original rows on this box. -/
theorem sound_occupation {b : ProjectionBox} {aspect : ℕ} {slab : Slab} (c : SlabCertificate slab)
    (hlo : slab.lower = (aspect:ℚ)) (hhi : slab.upper = ((aspect+1:ℕ):ℚ))
    (hK : slab.minCutoff ≤ b.kLo)
    (hload : slab.load ≤ (b.first:ℚ)*b.sineFloor)
    (hangle : slab.angle^2 ≤ (b.kLo:ℚ)^2*b.sineFloor) : b.Sound aspect := by
  intro n k θ hn hN hp hq _ _ hb
  obtain ⟨hfirst,_,hkLo,_,_,hsHi⟩ := hb
  have hS := sin_pos_of_pos_of_lt_pi hp (by linarith only [hq,pi_pos])
  have hC := cos_nonneg_of_mem_Icc ⟨by linarith only [hp,pi_pos],hq⟩
  have hσ := sineFloor_le hp hq hsHi
  have hσ₀ := sineFloor_nonneg b
  have hL : (slab.lower:ℝ)*(k:ℝ) ≤ n := by rw [hlo]; exact_mod_cast hn
  have hU : (n:ℝ) ≤ (slab.upper:ℝ)*k := by rw [hhi]; exact_mod_cast hN.le
  have hN' : (b.first:ℝ) ≤ n := by exact_mod_cast hfirst
  have hk' : (b.kLo:ℝ) ≤ k := by exact_mod_cast hkLo
  have hload' : (slab.load:ℝ) ≤ (b.first:ℝ)*(b.sineFloor:ℝ) := by exact_mod_cast hload
  have hangle' : (slab.angle:ℝ)^2 ≤ (b.kLo:ℝ)^2*(b.sineFloor:ℝ) := by exact_mod_cast hangle
  have hA : (slab.angle:ℝ) ≤ (k:ℝ)*sin θ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact hangle'.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2) hσ hσ₀ (sq_nonneg _))
  exact original_occupation_determinant
    ⟨c.geometry,hK.trans hkLo,hL,hU,hS,hload'.trans (mul_le_mul hN' hσ hσ₀ (Nat.cast_nonneg _)),hA⟩ c hC

#print axioms sineFloor_le
#print axioms sound_empty_phase
#print axioms sound_before_middle
#print axioms sound_occupation
end ProjectionBox
end RepositoryQuotientAudit

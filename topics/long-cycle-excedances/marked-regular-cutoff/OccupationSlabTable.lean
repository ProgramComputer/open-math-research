import OccupationSlabBridge
import OccupationParameters
import OccupationCosts

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability OccupationCertificate

theorem occupation_degree_mass_cast {K b : ℕ} (hb : 4 ≤ b) :
    (degreeMass K b:ℝ)=checkerDegreeMass K b := by
  by_cases h : b=4
  · simp [degreeMass,checkerDegreeMass,h]
  · simp [degreeMass,checkerDegreeMass,checkerDegreeFloor,h,show ¬b<4 by omega]
    by_cases h₈ : b=8 <;> split <;> simp [h₈]

theorem occupation_degree_floor_cast {b : ℕ} (hb : 4 ≤ b) :
    ((max 1 (((b-1:ℕ):ℚ)/4):ℚ):ℝ)=checkerDegreeFloor b := by
  by_cases h : b=4
  · subst b
    norm_num [checkerDegreeFloor]
  · have h₄ : 1 ≤ ((b-1:ℕ):ℚ)/4 := by
      have h₁ : (4:ℚ) ≤ ((b-1:ℕ):ℚ) := by exact_mod_cast (show 4 ≤ b-1 by omega)
      linarith
    simp [checkerDegreeFloor,h,max_eq_right h₄]

theorem occupation_slab_exponent (s : Slab) (hk : 13 ≤ s.minCutoff) : 3 ≤ s.exponent := by
  unfold Slab.exponent
  omega

theorem occupation_slab_tail_guard (s : Slab) (hs : s.geometry) :
    1 ≤ (s.load:ℝ)*(1-1/(s.minCutoff:ℝ))/(2*(s.exponent:ℝ)*s.upper)*(33^2+1) := by
  obtain ⟨hlo,hhi,_,he,_,_,_,hguard,_,_⟩ := hs
  have hx : (0:ℝ) < s.upper := by exact_mod_cast (show (0:ℚ) < s.upper by linarith)
  have he₀ : (0:ℝ) < s.exponent := by exact_mod_cast he
  have hguard' : 2*(s.exponent:ℝ)*(s.upper:ℝ) ≤
      (33^2+1)*(s.load:ℝ)*(1-1/(s.minCutoff:ℝ)) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hguard
    dsimp only [firstOmitted,Slab.firstLength] at h
    push_cast at h
    exact h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hguard']

/-- This table contains actual bounds for every centered subproduct and
truncation. The numerical rows are indexed by the absolute physical odd pole. -/
def occupation_slab_table {n k : ℕ} (s : Slab) (c : SlabCertificate s)
    {θ : ℝ} (hKk : s.minCutoff ≤ k) (hS : 0 < sin θ) (hload : (s.load:ℝ) ≤ (n:ℝ)*sin θ^2)
    (hsize : (n:ℝ) ≤ (s.upper:ℝ)*k) (hangle : (s.angle:ℝ) ≤ (k:ℝ)*sin θ)
    (a : ℤ) (ha : (occupationPole a).natAbs ∈ centers) (S : Finset ℤ) (haS : a ∉ S) (N : ℕ) :
    OccupationTable k N s.last scale (cos θ) (sin θ) a S := by
  let A := (occupationPole a).natAbs
  let l := c.linear[A/2]!
  let Q := c.q[A/2]!
  let ell (b : ℕ) := if b=0 then 0 else l[b]!
  have hlo := c.geometry.1
  have hhi := c.geometry.2.1
  have hK := c.geometry.2.2.1
  have heK := c.geometry.2.2.2.2.1
  have hav := c.geometry.2.2.2.2.2.1
  have hu₆ := c.geometry.2.2.2.2.2.2.1
  have he := occupation_slab_exponent s hK
  have hx : (0:ℝ) < s.upper := by exact_mod_cast (show (0:ℚ) < s.upper by linarith)
  have hu : (0:ℝ) ≤ s.load := by exact_mod_cast (show (0:ℚ) ≤ s.load by linarith)
  have hA : (0:ℝ) < s.angle := by exact_mod_cast hav.1
  have hc : recurrenceCheck s l Q=true := c.recurrenceValid A ha
  refine ⟨ell,fun b => Q[b]!,by decide,by simp [ell],recurrence_zero hc,?_,?_⟩
  · intro T hT b hb
    apply occupation_linear_table he (by omega) heK hKk hx hu hS hload hsize hA hangle
      (occupation_slab_tail_guard s c.geometry) a ell _ T (fun h => haS (hT h)) b hb
    intro j h₄ hj
    let g := max 1 (((j-1:ℕ):ℚ)/4)-1/(s.minCutoff:ℚ)
    have hg : (g:ℝ)=checkerDegreeFloor j-1/(s.minCutoff:ℝ) := by
      dsimp only [g]
      rw [Rat.cast_sub,occupation_degree_floor_cast h₄]
      push_cast
      rfl
    have hstar := occupation_star_le_gap s a g
    rw [hg] at hstar
    have hnum := linear_le_units (c.linearValid A ha) hj
    change (if j<4 then 0 else degreeMass s.minCutoff j*gap s A g/s.angle) ≤ tickValue l[j]! at hnum
    rw [if_neg (by omega : ¬j<4)] at hnum
    have hreal : (degreeMass s.minCutoff j:ℝ)*(gap s A g:ℝ)/(s.angle:ℝ) ≤ (l[j]!:ℝ)/scale := by
      have hh := (Rat.cast_le (K:=ℝ)).mpr hnum
      simpa only [tickValue,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast] using hh
    rw [occupation_degree_mass_cast h₄] at hreal
    have ⟨_,h₁,h₂,h₃,h₄'⟩ := primitive_checker_numerator_inputs (originalProbability_spec (by omega : 2 ≤ k))
      (by omega : 2 ≤ k)
    have hpos := primitive_all_checker_bin_mass (N:=N) (i:=j) (by omega : 2 ≤ s.minCutoff) hKk
      (numeratorDiff k (originalProbability k)) h₁ h₂ h₃ h₄'
    have hn : 0 ≤ checkerDegreeMass s.minCutoff j :=
      le_trans (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => abs_nonneg _))) hpos
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstar hn) hA.le).trans
      (by simpa only [ell,if_neg (show j≠0 by omega)] using hreal)
  · intro m hm
    simpa only [ell,Nat.succ_ne_zero,if_false] using recurrence_le_units hc hm

#print axioms occupation_slab_table
end OpenMathResearch.LongCycleExcedances

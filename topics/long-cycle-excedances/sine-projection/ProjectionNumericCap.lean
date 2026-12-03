import ProjectionBoxGeometry
import LowerAspect13MinorArithmetic
import IntermediateMinorDensity

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real Finset OpenMathResearch.LongCycleExcedances OpenMathResearch.IntermediateMinorPoles
open private poisson_peak_stirling from IntermediateMinorDensity

/-- Rational phase cap at a positive half-integer lower height. -/
def projectionPhase (a b lo : ℕ) : ℚ :=
  let t := (lo:ℚ)/2
  let p := (22/7:ℚ)
  let g := ((16*(a-1)).sqrt:ℚ)/4
  p/t + p*(1+(p/t)^2)^(b/2)*(1/t+2/(5*g))

theorem projection_phase_le {k a b lo : ℕ} {s r u : ℝ}
    (ha : 2 ≤ a) (hk : a ≤ k) (hK : k ≤ b)
    (hlo : 0 < lo) (hs : (lo:ℝ)/2 ≤ s)
    (hr : 0 ≤ r) (hrs : r^2 = s^2+π^2)
    (hu : ∀ C : ℝ, (r/s)^(k-1) ≤ C →
      |u| ≤ π*C*(∑' i : ℕ, poissonTerm (k-1) (s*(i+1:ℕ)))) :
    π/s+|u| ≤ (projectionPhase a b lo:ℝ) := by
  let t := (lo:ℝ)/2
  let p := (22/7:ℝ)
  let g := (Nat.sqrt (16*(a-1)):ℝ)/4
  have ht : 0 < t := div_pos (Nat.cast_pos.mpr hlo) (by norm_num)
  have hs₀ := ht.trans_le hs
  have hp : π ≤ p := by dsimp only [p]; linarith only [pi_lt_d6]
  have hp₀ := pi_pos.trans_le hp
  have ha' : 0 < 16*(a-1) := by omega
  have hg : 0 < g := div_pos (Nat.cast_pos.mpr (Nat.sqrt_pos.mpr ha')) (by norm_num)
  have hgsq : (Nat.sqrt (16*(a-1)):ℝ)^2 ≤ 16*((a-1:ℕ):ℝ) := by
    exact_mod_cast Nat.sqrt_le' (16*(a-1))
  have hak : ((a-1:ℕ):ℝ) ≤ ((k-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_le_sub_right hk 1
  have hroot : g ≤ √((k-1:ℕ):ℝ) := by
    apply (Real.le_sqrt hg.le (Nat.cast_nonneg _)).mpr
    dsimp only [g]
    rw [div_pow]
    linarith only [hgsq,hak]
  have hm := gamma_mesh_peak (show 1 ≤ k-1 by omega) hs₀
  simp only [Nat.cast_add_one] at hm
  have hmesh : (∑' i : ℕ, poissonTerm (k-1) (s*(i+1:ℕ))) ≤ 1/t+2/(5*g) := by
    simp only [Nat.cast_add_one]
    apply hm.trans
    exact add_le_add (one_div_le_one_div_of_le ht hs)
      ((poisson_peak_stirling (show 0 < k-1 by omega)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hroot (by norm_num))))
  let C := (1+(p/t)^2)^(b/2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hphase := hu C (projection_radius_power hK ht hs hr hrs hp)
  have hmesh' : 0 ≤ 1/t+2/(5*g) := by positivity
  have hsum := (mul_le_mul_of_nonneg_left hmesh (mul_nonneg pi_pos.le hC)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hC) hmesh')
  have hangle : π/s ≤ p/t := div_le_div₀ hp₀.le hp ht hs
  apply (add_le_add hangle (hphase.trans hsum)).trans_eq
  dsimp only [projectionPhase,t,p,C,g]
  push_cast
  rfl

theorem projection_exp_cap {q cap : ℚ} (hq : 0 ≤ q)
    (hcap : 1/(1+Box.lowerTaylor q) < cap) : exp (-(q:ℝ)) < (cap:ℝ) := by
  have hq' : 0 ≤ (q:ℝ) := Rat.cast_nonneg.mpr hq
  have he : (Box.lowerTaylor q:ℝ) = ∑ j ∈ range 16, (q:ℝ)^(j+1)/((j+1).factorial:ℝ) := by
    simp [Box.lowerTaylor]
  have hpos : 0 ≤ (Box.lowerTaylor q:ℝ) := by rw [he]; positivity
  have ht := sum_le_exp_of_nonneg hq' 17
  rw [show (17:ℕ)=16+1 by decide,sum_range_succ'] at ht
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at ht
  have hupper : 1+(Box.lowerTaylor q:ℝ) ≤ exp (q:ℝ) := by rw [he]; linarith only [ht]
  rw [exp_neg,←one_div]
  apply (one_div_le_one_div_of_le (by positivity : 0 < 1+(Box.lowerTaylor q:ℝ)) hupper).trans_lt
  exact_mod_cast hcap

#print axioms projection_phase_le
#print axioms projection_exp_cap
end RepositoryQuotientAudit

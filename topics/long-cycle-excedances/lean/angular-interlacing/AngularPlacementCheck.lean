import AngularPlacementEnvelope
import AngularFenceData

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

private theorem exp_neg_nat_log_two (m : ℕ) :
    exp (-((m:ℝ)*log 2)) = 1/(2:ℝ)^m := by
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]

/-- Discrete witnesses only involve integers. Their two power inequalities
enclose the true exponential, uniformly at any admissible rational angle. -/
theorem angularFence_sound (f : AngularFence) (ok : f.OK=true) :
    let t := (f.a:ℝ)/f.b
    (f.l:ℝ)/2^f.d < exp (-(π*(cos (π*t)/sin (π*t)))) ∧
    exp (-(π*(cos (π*t)/sin (π*t)))) < (f.u:ℝ)/2^f.e := by
  rcases f with ⟨a,b,m,M,l,d,u,e⟩
  simp only [AngularFence.OK,decide_eq_true_eq] at ok
  obtain ⟨ha,hb,hml,hMu,hleft,hright⟩ := ok
  dsimp only
  have haR : (0:ℝ)<a := by exact_mod_cast ha
  have hbR : (0:ℝ)<b := by exact_mod_cast (show 0 < b by omega)
  have ht : 0 < (a:ℝ)/b := div_pos haR hbR
  have hfrac : (a:ℝ)/b ≤ 1/7 := (div_le_iff₀ hbR).mpr (by
    have v : (7:ℝ)*a ≤ b := by exact_mod_cast hb
    linarith only [v])
  let h := π*(cos (π*((a:ℝ)/b))/sin (π*((a:ℝ)/b)))
  obtain ⟨henvlo,henvhi⟩ := phase_cotangent_height_envelope ht hfrac
  have ml : (m:ℝ)*693147181*2*a*b + 16*(10:ℝ)^9*7*(a:ℝ)^2 ≤ 32*(10:ℝ)^9*(b:ℝ)^2 := by
    exact_mod_cast hml
  have Mu : 16*(10:ℝ)^9*(b:ℝ)^2 ≤ (M:ℝ)*693147180*a*b + 48*(10:ℝ)^9*(a:ℝ)^2 := by
    exact_mod_cast hMu
  have hmR : (m:ℝ)*(693147181/10^9) ≤ 16*(1/((a:ℝ)/b)-(7/2)*((a:ℝ)/b)) := by
    field_simp
    nlinarith only [ml]
  have hMR : 16*(1/((a:ℝ)/b)-3*((a:ℝ)/b)) ≤ (M:ℝ)*(693147180/10^9) := by
    field_simp
    nlinarith only [Mu]
  have logLo : 693147180/10^9 ≤ log 2 := by linarith only [log_two_gt_d9]
  have logHi : log 2 ≤ 693147181/10^9 := by linarith only [log_two_lt_d9]
  have lo : (m:ℝ)*log 2 ≤ 16*h :=
    ((mul_le_mul_of_nonneg_left logHi (Nat.cast_nonneg m)).trans hmR).trans
      (mul_le_mul_of_nonneg_left henvlo (by norm_num : (0:ℝ)≤16))
  have hi : 16*h ≤ (M:ℝ)*log 2 :=
    ((mul_le_mul_of_nonneg_left henvhi (by norm_num : (0:ℝ)≤16)).trans hMR).trans
      (mul_le_mul_of_nonneg_left logLo (Nat.cast_nonneg M))
  have hpow : exp (-h)^16 = exp (-(16*h)) := by
    rw [←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ltL : ((l:ℝ)/2^d)^16 < 1/(2:ℝ)^M := by
    rw [div_pow]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,←pow_mul,Nat.mul_comm d 16]
    exact_mod_cast hleft
  have ltU : 1/(2:ℝ)^m < ((u:ℝ)/2^e)^16 := by
    rw [div_pow]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,←pow_mul,Nat.mul_comm e 16]
    exact_mod_cast hright
  refine ⟨lt_of_pow_lt_pow_left₀ 16 (exp_pos _).le ?_,
    lt_of_pow_lt_pow_left₀ 16 (by positivity) ?_⟩
  · change ((l:ℝ)/2^d)^16 < exp (-h)^16
    rw [hpow]
    exact ltL.trans_le ((exp_neg_nat_log_two M).symm.le.trans (exp_le_exp.mpr (neg_le_neg hi)))
  · change exp (-h)^16 < ((u:ℝ)/2^e)^16
    rw [hpow]
    exact ((exp_le_exp.mpr (neg_le_neg lo)).trans (exp_neg_nat_log_two m).le).trans_lt ltU

#print axioms angularFence_sound
end OpenMathResearch.LongCycleExcedances

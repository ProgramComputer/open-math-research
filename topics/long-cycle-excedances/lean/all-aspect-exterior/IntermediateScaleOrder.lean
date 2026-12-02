import IntermediateRankSuppression
import IntermediateRowAlgebra
import IntermediateIntegerSeam
import AdaptiveFrontWeights

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances

/-- The scale at which the two actual adjacent monomials have equal magnitude. -/
def intermediateExteriorScale (n k h : ℕ) : ℝ :=
  let α := windowAlpha (enumerator n k) n
  (α h/α (h+1))*((h:ℝ)/((h:ℝ)+1))^n

private theorem central_mesh {n j : ℕ} (hn : 1000 ≤ n) (hj : j ≤ uniformJoinRank n+1) :
    4*j^2 ≤ n := by
  have hs : 30 ≤ sqrt (n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by
    have hr : (1000:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hf : (uniformJoinRank n:ℝ) ≤ 7/20*sqrt n := Nat.floor_le (by positivity)
  have h : (j:ℝ) ≤ (uniformJoinRank n:ℝ)+1 := by exact_mod_cast hj
  have h' : (j:ℝ) ≤ sqrt n/2 := by linarith only [h,hf,hs]
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg j : (0:ℝ) ≤ j) h' 2
  have hn' := sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  exact_mod_cast (show (4:ℝ)*(j:ℝ)^2 ≤ n by nlinarith only [sq,hn'])

private theorem central_alpha_pos {n k j : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (hc : 2*k ≤ n) (hK : n ≤ 20*k) (hj : 0 < j) (hJ : j ≤ uniformJoinRank n+1) :
    0 < windowAlpha (enumerator n k) n j :=
  (show 0 < 99/(100*(1+(8/3:ℝ)*((k:ℝ)*j/n))) by positivity).trans_le
    (original_intermediate_front_alpha_lower_at_rank_from_two hn hN.le hj hc (by omega) hJ)

theorem intermediate_scale_pos_from_two {n k h : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (hc : 2*k ≤ n) (hK : n ≤ 20*k) (hh : 0 < h) (hH : h ≤ uniformJoinRank n) :
    0 < intermediateExteriorScale n k h := by
  have ha := central_alpha_pos hn hN hc hK hh (by omega)
  have hb := central_alpha_pos hn hN hc hK (Nat.succ_pos h) (by omega)
  exact mul_pos (div_pos ha hb) (by positivity)

/-- Consecutive balances of the actual permutation coefficients are separated
even after allowing the full width of both signed windows. -/
theorem intermediate_scale_gap_from_two {n k h : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (hc : 2*k ≤ n) (hK : n ≤ 20*k) (hh : 0 < h) (hH : h+1 ≤ uniformJoinRank n) :
    20*intermediateExteriorScale n k h < intermediateExteriorScale n k (h+1) := by
  let α := windowAlpha (enumerator n k) n
  let ρ := α h/α (h+1)
  let σ := α (h+1)/α (h+2)
  let q := frontInverseGrowth n h
  have ha : 0 < α h := central_alpha_pos hn hN hc hK hh (by omega)
  have hb : 0 < α (h+1) := central_alpha_pos hn hN hc hK (by omega) (by omega)
  have hd : 0 < α (h+2) := central_alpha_pos hn hN hc hK (by omega) (by omega)
  have hρ : 0 < ρ := div_pos ha hb
  have h21 : n ≤ 21*k := by omega
  have hsup := original_intermediate_rank_suppression_from_two hn hN.le hc h21 hh (by
    change h ≤ uniformJoinRank n
    omega)
  have hproduct : ρ*q < 1/150 := calc
    ρ*q ≤ ρ*exp (-((n:ℝ)/((h:ℝ)+1)^2)) :=
      mul_le_mul_of_nonneg_left (front_growth_exponential n hh) hρ.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ρ (α (h+1)/α h)) (exp_pos _).le
    _ < _ := hsup
  have hmesh : 4*(h+2)^2 ≤ n := central_mesh hn (by omega)
  have hr := original_intermediate_window_ratio_from_two hn hN.le hc h21 (p:=h+2) (q:=h+1)
    (by omega) (by omega) hmesh (by change h+1 ≤ uniformJoinRank n+1; omega)
  have hbnd : α (h+2)/α (h+1) ≤ 128/25 := by
    change α (h+2)/α (h+1) ≤ (128/25:ℝ)*max 1 (((h+1:ℕ):ℝ)/(h+2:ℕ)) at hr
    have hdiv : (((h+1:ℕ):ℝ)/(h+2:ℕ)) ≤ 1 := (div_le_one (by positivity)).mpr (by
      exact_mod_cast Nat.le_succ (h+1))
    simpa only [max_eq_left hdiv,mul_one] using hr
  have hlo : (25/128:ℝ) ≤ σ := (le_div_iff₀ hd).mpr (by
    linarith only [(div_le_iff₀ hb).mp hbnd])
  have hbare : q*(((h:ℝ)+1)/((h:ℝ)+2))^n = ((h:ℝ)/((h:ℝ)+1))^n := by
    unfold q frontInverseGrowth
    rw [←mul_pow]
    congr 1
    have h1 : (h:ℝ)+1 ≠ 0 := by positivity
    have h2 : (h:ℝ)+2 ≠ 0 := by positivity
    field_simp [h1,h2]
    ring
  have bound : 20*(ρ*q) < σ := by linarith only [hproduct,hlo]
  change 20*(ρ*((h:ℝ)/((h:ℝ)+1))^n) < σ*((((h+1:ℕ):ℝ))/(((h+1:ℕ):ℝ)+1))^n
  push_cast
  rw [←hbare,show (h:ℝ)+1+1=(h:ℝ)+2 by ring]
  simpa only [mul_assoc] using mul_lt_mul_of_pos_right bound
    (show 0 < (((h:ℝ)+1)/((h:ℝ)+2))^n by positivity)

/-- Bounding just the last scale avoids a uniform loss at rank one. -/
theorem intermediate_last_scale_cap_from_two {n k : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (hc : 2*k ≤ n) (hK : n ≤ 20*k) :
    (23/20:ℝ)*intermediateExteriorScale n k (uniformJoinRank n) <
      exp (-exteriorIntegerSeamLog n) := by
  let H := uniformJoinRank n
  have hs : 30 ≤ sqrt (n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by
    have hr : (1000:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have h₂ : 2 ≤ H := Nat.le_floor (by
    change (2:ℝ) ≤ 7/20*sqrt n
    linarith only [hs])
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  have h21 : n ≤ 21*k := by omega
  have hmesh : 4*H^2 ≤ n := central_mesh hn (Nat.le_succ _)
  have hr := original_intermediate_window_ratio_from_two hn hN.le hc h21 (p:=H) (q:=H+1)
    (by omega) (by omega) hmesh (by rfl)
  let α := windowAlpha (enumerator n k) n
  change α H/α (H+1) ≤ (128/25:ℝ)*max 1 (((H+1:ℕ):ℝ)/H) at hr
  have hd : (H:ℝ)+1 ≤ (3/2:ℝ)*H := by
    have h : (2:ℝ) ≤ H := by exact_mod_cast h₂
    linarith only [h]
  push_cast at hr
  have hratio : max 1 (((H:ℝ)+1)/H) ≤ 3/2 :=
    max_le (by norm_num) ((div_le_iff₀ hp).mpr hd)
  have cost : (23/20:ℝ)*(α H/α (H+1)) ≤ 459/40 := by linarith only [hr,hratio]
  have hb := mul_le_mul_of_nonneg_right cost
    (show 0 ≤ ((H:ℝ)/((H:ℝ)+1))^n by positivity)
  exact (by simpa only [intermediateExteriorScale,←mul_assoc] using hb :
    (23/20:ℝ)*intermediateExteriorScale n k H ≤ (459/40:ℝ)*((H:ℝ)/((H:ℝ)+1))^n).trans_lt
    (intermediate_cap_before_integer_seam (by omega))

theorem intermediate_scale_pos {n k h : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (hc : 4*k ≤ n) (hK : n ≤ 20*k) (hh : 0 < h) (hH : h ≤ uniformJoinRank n) :
    0 < intermediateExteriorScale n k h :=
  intermediate_scale_pos_from_two hn hN (by omega) hK hh hH

theorem intermediate_scale_gap {n k h : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (hc : 4*k ≤ n) (hK : n ≤ 20*k) (hh : 0 < h) (hH : h+1 ≤ uniformJoinRank n) :
    20*intermediateExteriorScale n k h < intermediateExteriorScale n k (h+1) :=
  intermediate_scale_gap_from_two hn hN (by omega) hK hh hH

theorem intermediate_last_scale_cap {n k : ℕ} (hn : 1000 ≤ n) (hN : n < 10000)
    (hc : 4*k ≤ n) (hK : n ≤ 20*k) :
    (23/20:ℝ)*intermediateExteriorScale n k (uniformJoinRank n) <
      exp (-exteriorIntegerSeamLog n) :=
  intermediate_last_scale_cap_from_two hn hN (by omega) hK

#print axioms intermediate_scale_gap
#print axioms intermediate_last_scale_cap
end RepositoryQuotientAudit

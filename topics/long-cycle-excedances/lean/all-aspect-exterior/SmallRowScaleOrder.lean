import IntermediateScaleOrder
import WeightedOriginalRatios

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real Finset LongCycles OpenMathResearch.LongCycleExcedances

private theorem small_row_scale_mesh {n j : ℕ} (hn : 251 ≤ n)
    (hj : j ≤ uniformJoinRank n+1) : 4*j^2 ≤ n := by
  have hsq : (15:ℝ) ≤ sqrt (n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by
    norm_num
    exact_mod_cast (show 225 ≤ n by omega))
  have hf : (uniformJoinRank n:ℝ) ≤ 7/20*sqrt n := Nat.floor_le (by positivity)
  have h : (j:ℝ) ≤ (uniformJoinRank n:ℝ)+1 := by exact_mod_cast hj
  have hj' : (j:ℝ) ≤ sqrt n/2 := by linarith only [h,hf,hsq]
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg j : (0:ℝ) ≤ j) hj' 2
  have hN := sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  exact_mod_cast (show (4:ℝ)*(j:ℝ)^2 ≤ n by nlinarith only [sq,hN])

private theorem small_row_scale_alpha_pos {n k p : ℕ} (hn : 251 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n) (hp : 0 < p) (hH : p ≤ uniformJoinRank n+1) :
    0 < windowAlpha (enumerator n k) n p := by
  have lo := original_weighted_lower_envelope (q:=p) (by omega : 64 ≤ n) hk hkn hp
    (small_row_scale_mesh hn hH)
  exact (show 0 < min 1 ((n:ℝ)/((k:ℝ)*p))/5 from
    div_pos (lt_min (by norm_num) (by
      have hnn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hkk : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hpp : (0:ℝ) < p := Nat.cast_pos.mpr hp
      positivity)) (by norm_num)).trans_le lo

theorem small_row_scale_pos {n k h : ℕ} (hn : 251 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n) (hh : 0 < h) (hH : h ≤ uniformJoinRank n) :
    0 < intermediateExteriorScale n k h := by
  have ha := small_row_scale_alpha_pos hn hk hkn hh (by omega)
  have hb := small_row_scale_alpha_pos hn hk hkn (Nat.succ_pos h) (by omega)
  exact mul_pos (div_pos ha hb) (by positivity)

/-- For the original scale, the right endpoint of one window precedes
the left endpoint of the next. -/
theorem small_row_scale_separated {n k h : ℕ} (hn : 251 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n) (hh : 0 < h) (hH : h+1 ≤ uniformJoinRank n) :
    (23/20:ℝ)*intermediateExteriorScale n k h <
      (17/20:ℝ)*intermediateExteriorScale n k (h+1) := by
  let α := windowAlpha (enumerator n k) n
  let ρ := α h/α (h+1)
  let σ := α (h+1)/α (h+2)
  let q := frontInverseGrowth n h
  have ha := small_row_scale_alpha_pos hn hk hkn hh (by omega)
  have hb := small_row_scale_alpha_pos hn hk hkn (p:=h+1) (by omega) (by omega)
  have hd := small_row_scale_alpha_pos hn hk hkn (p:=h+2) (by omega) (by omega)
  have hρ : 0 < ρ := div_pos ha hb
  have hρle := original_weighted_coefficient_ratio (p:=h) (q:=h+1) (by omega : 64 ≤ n)
    hk hkn hh (by omega) (small_row_scale_mesh hn (by omega))
  change ρ ≤ 5 * max 1 (((h+1:ℕ):ℝ)/h) at hρle
  have hhR : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hcapped : max 1 (((h+1:ℕ):ℝ)/h) ≤ 2 := by
    apply max_le (by norm_num)
    push_cast
    exact (div_le_iff₀ (by positivity : (0:ℝ)<h)).mpr (by linarith)
  have hρ10 : ρ ≤ 10 := by linarith only [hcapped,hρle]
  have hσle := original_weighted_coefficient_ratio (p:=h+2) (q:=h+1) (by omega : 64 ≤ n)
    hk hkn (by omega) (by omega) (small_row_scale_mesh hn (by omega))
  change α (h+2)/α (h+1) ≤ 5 * max 1 (((h+1:ℕ):ℝ)/(h+2:ℕ)) at hσle
  have hle : (((h+1:ℕ):ℝ)/(h+2:ℕ)) ≤ 1 := (div_le_one (by positivity)).mpr (by
    exact_mod_cast (show h+1 ≤ h+2 by omega))
  rw [max_eq_left hle,mul_one] at hσle
  have hσ : (1/5:ℝ) ≤ σ := (le_div_iff₀ hd).mpr (by
    linarith only [(div_le_iff₀ hb).mp hσle])
  have hright : (h:ℝ)+1 ≤ (7/20:ℝ)*sqrt n := by
    have hh' : (h:ℝ)+1 ≤ (uniformJoinRank n:ℝ) := by exact_mod_cast hH
    exact hh'.trans (Nat.floor_le (by positivity))
  have hgeom : (8:ℝ) ≤ (n:ℝ)/((h:ℝ)+1)^2 := by
    have sq := pow_le_pow_left₀ (by positivity) hright 2
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg n)] at sq
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [sq,sq_nonneg ((h:ℝ)+1)]
  have hexp : exp (-(8:ℝ)) < 1/100 := by
    rw [exp_neg, ←one_div, div_lt_iff₀ (exp_pos _)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 8) 4
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith
  have hq : q < 1/100 := (front_growth_exponential n hh).trans_lt
    ((exp_le_exp.mpr (neg_le_neg hgeom)).trans_lt hexp)
  have hprod : ρ*q < 10*(1/100) := calc
    _ < ρ*(1/100) := mul_lt_mul_of_pos_left hq hρ
    _ ≤ _ := mul_le_mul_of_nonneg_right hρ10 (by norm_num)
  have hbare : q*(((h:ℝ)+1)/((h:ℝ)+2))^n = ((h:ℝ)/((h:ℝ)+1))^n := by
    unfold q frontInverseGrowth
    rw [←mul_pow]
    congr 1
    have h1 : (h:ℝ)+1 ≠ 0 := by positivity
    have h2 : (h:ℝ)+2 ≠ 0 := by positivity
    field_simp [h1,h2]
    ring
  have bound : (23/20:ℝ)*(ρ*q) < (17/20:ℝ)*σ := by linarith only [hprod,hσ]
  change (23/20:ℝ)*(ρ*((h:ℝ)/((h:ℝ)+1))^n) <
    (17/20:ℝ)*(σ*((((h+1:ℕ):ℝ))/(((h+1:ℕ):ℝ)+1))^n)
  push_cast
  rw [←hbare,show (h:ℝ)+1+1=(h:ℝ)+2 by ring]
  simpa only [mul_assoc] using mul_lt_mul_of_pos_right bound
    (show 0 < (((h:ℝ)+1)/((h:ℝ)+2))^n by positivity)

/-- The largest exterior window lies strictly below the first angular sample. -/
theorem small_row_last_scale_cap {n k : ℕ} (hn : 251 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (23/20:ℝ)*intermediateExteriorScale n k (uniformJoinRank n) <
      exp (-exteriorIntegerSeamLog n) := by
  let H := uniformJoinRank n
  let α := windowAlpha (enumerator n k) n
  have hsq : (15:ℝ) ≤ sqrt (n:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by
    norm_num
    exact_mod_cast (show 225 ≤ n by omega))
  have h5 : 5 ≤ H := Nat.le_floor (by
    change (5:ℝ) ≤ 7/20*sqrt n
    linarith only [hsq])
  have hpos : (0:ℝ) < H := Nat.cast_pos.mpr (by omega)
  have r := original_weighted_coefficient_ratio (p:=H) (q:=H+1) (by omega : 64 ≤ n)
    hk hkn (by omega) (by omega) (small_row_scale_mesh hn (by rfl))
  change α H/α (H+1) ≤ 5*max 1 (((H+1:ℕ):ℝ)/H) at r
  have h5R : (5:ℝ) ≤ H := by exact_mod_cast h5
  have hm : max 1 (((H+1:ℕ):ℝ)/H) ≤ (6/5:ℝ) := by
    apply max_le (by norm_num)
    push_cast
    exact (div_le_iff₀ hpos).mpr (by linarith only [h5R])
  have hc : (23/20:ℝ)*(α H/α (H+1)) ≤ 459/40 := by linarith only [r,hm]
  have hb := mul_le_mul_of_nonneg_right hc (show 0 ≤ ((H:ℝ)/((H:ℝ)+1))^n by positivity)
  exact (by simpa only [intermediateExteriorScale,←mul_assoc] using hb :
    (23/20:ℝ)*intermediateExteriorScale n k H ≤ (459/40:ℝ)*((H:ℝ)/((H:ℝ)+1))^n).trans_lt
    (intermediate_cap_before_integer_seam (by omega))

#print axioms small_row_scale_pos
#print axioms small_row_scale_separated
#print axioms small_row_last_scale_cap
end RepositoryQuotientAudit

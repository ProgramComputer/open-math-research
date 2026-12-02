import WeightedCycleBounds
import WeightedRatioEstimates
import WeightedColorLowerTransfer

open Finset Real OpenMathResearch.WeightedCycles OpenMathResearch.LongCycleExcedances
namespace RepositoryQuotientAudit
open LongCycles

/-- The original unweighted strict-excedance coefficient, normalized at its own rank. -/
private noncomputable abbrev alpha (n k p : ℕ) : ℝ := (enumerator n k).coeff p / (p:ℝ)^n

private theorem occupancy_power {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 1 ≤ d) :
    (1 - 1/d)^n ≤ exp (-((n:ℝ)/d)) := by
  have N : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have D : 0 < d := by linarith
  have arg : (n:ℝ)/d ≤ n := (div_le_iff₀ D).mpr (by nlinarith)
  have h := Real.one_sub_div_pow_le_exp_neg arg
  rwa [show (n:ℝ)/d/n = 1/d by field_simp] at h

theorem original_weighted_upper_envelope {n k p : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hp : 0 < p) :
    (enumerator n k).coeff p / (p:ℝ)^n ≤ min 1 ((n:ℝ)/(k*p)) := by
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have P : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  apply le_min
  · have a := (original_color_acceptance_error hn hp hk).1
    rw [sub_div,sub_nonneg] at a
    exact a.trans ((div_le_one (by positivity)).mpr (ColorAnchor.realCount_bounds n p k).2)
  · apply (le_div_iff₀ (mul_pos K P)).mpr
    rw [mul_comm]
    apply original_normalized_coefficient_bound_of_weighted_cycles hn hp hk
    intro w s ne hw
    exact weighted_count_upper w s K hw ne

theorem original_weighted_lower_envelope {n k q : ℕ}
    (hn : 64 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) (hq : 0 < q) (hm : 4*q^2 ≤ n) :
    min 1 ((n:ℝ)/(k*q))/5 ≤ (enumerator n k).coeff q / (q:ℝ)^n := by
  have N : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have Q : (1:ℝ) ≤ q := by exact_mod_cast hq
  have K : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have Qpos : 0 < (q:ℝ) := by positivity
  have Kpos : 0 < (k:ℝ) := by positivity
  have D := one_le_mul_of_one_le_of_one_le K Q
  have hqpow := occupancy_power (n:=n) (by omega) Q
  have hkpow := occupancy_power (n:=n) (by omega) D
  have expo := one_sub_exp_envelope (div_nonneg N.le (mul_pos Kpos Qpos).le)
  have raw := original_normalized_coefficient_lower_of_weighted_cycles hkn hq hk
    (fun w s _ hw h => (weighted_count_sandwich w s Kpos hw
      ((clipped_sum_ge_iff w k s Kpos.le hw).mp h)).1)
  have error := rank_error_budget (q:=(q:ℝ)) (n:=(n:ℝ)) (by exact_mod_cast hn) Qpos
    (by exact_mod_cast hm)
  have m : 1/(q:ℝ) ≤ min 1 ((n:ℝ)/(k*q)) := by
    apply le_min
    · exact (div_le_one Qpos).mpr Q
    · rw [div_le_div_iff₀ Qpos (mul_pos Kpos Qpos)]
      simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn : (k:ℝ) ≤ n) Qpos.le
  have loss : 2*(n:ℝ)*exp (-((n:ℝ)/q)) ≤ (1/120:ℝ)/q := by
    apply (le_div_iff₀ Qpos).mpr
    linarith only [error]
  rw [show (1/120:ℝ)/q = (1/120:ℝ)*(1/q) by ring] at loss
  have scaled := mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 1/120)
  have approx := mul_le_mul_of_nonneg_left hqpow (show 0 ≤ 2*(n:ℝ) by positivity)
  linarith only [raw,hkpow,expo,approx,loss,scaled]

/-- The near denominator rank controls every numerator rank. -/
theorem original_weighted_coefficient_ratio {n k p q : ℕ} (hn : 64 ≤ n)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hp : 0 < p) (hq : 0 < q) (hm : 4*q^2 ≤ n) :
    ((enumerator n k).coeff p / (p:ℝ)^n) / ((enumerator n k).coeff q / (q:ℝ)^n) ≤
      5 * max 1 ((q:ℝ)/p) := by
  have N : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have P : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have Q : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have up := original_weighted_upper_envelope (n:=n) (by omega) hk hp
  have lo := original_weighted_lower_envelope hn hk hkn hq hm
  have M : 0 < min 1 ((n:ℝ)/(k*q)) := lt_min (by norm_num) (by positivity)
  have A : 0 < alpha n k q := lt_of_lt_of_le (div_pos M (by norm_num)) lo
  apply (div_le_iff₀ A).mpr
  have r : 0 ≤ max 1 ((q:ℝ)/p) := le_trans zero_le_one (le_max_left _ _)
  have den := mul_le_mul_of_nonneg_left lo r
  have compare : min 1 ((n:ℝ)/(k*p)) ≤ max 1 ((q:ℝ)/p) * min 1 ((n:ℝ)/(k*q)) := by
    by_cases z : 1 ≤ (n:ℝ)/(k*q)
    · rw [min_eq_left z,mul_one]
      exact (min_le_left _ _).trans (le_max_left _ _)
    rw [min_eq_right (le_of_not_ge z)]
    calc
      _ ≤ (n:ℝ)/(k*p) := min_le_right _ _
      _ = (q:ℝ)/p * ((n:ℝ)/(k*q)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith only [up,compare,den]

#print axioms original_weighted_coefficient_ratio
end RepositoryQuotientAudit

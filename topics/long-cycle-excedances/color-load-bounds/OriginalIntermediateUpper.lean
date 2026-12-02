import IntermediateColorBudget
import RepositoryColorAlpha

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real LongCycles OpenMathResearch.LongCycleExcedances ColorAnchor

/-- Split at the rounded length 2a/3. Each shorter color cycle must exceed
its mean load. The remaining color permutations occupy at most 1/b of the baseline. -/
private theorem intermediate_scaled_acceptance {n p k : ℕ} (hp : 0 < p)
    (hk : 0 < k) (hkn : k ≤ n) :
    let a := (k:ℝ)*p/n
    3/2 ≤ a → a*(realCount n p k/(p:ℝ)^n) ≤ 3/2+(2/3)*a^2*exp (-(k:ℝ)/15) := by
  let a := (k:ℝ)*p/n
  change 3/2 ≤ a → _
  intro ha
  let b : ℕ := ⌈(2/3:ℝ)*a⌉₊
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (hk.trans_le hkn)
  have hpp : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hap : 0 < a := by linarith only [ha]
  have ha_le : a ≤ (p:ℝ) := by
    apply (div_le_iff₀ hn).mpr
    simpa only [mul_comm (p:ℝ) (n:ℝ)] using
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn : (k:ℝ) ≤ n) hpp.le
  have hb_le : b ≤ p := Nat.ceil_le.mpr (by linarith only [ha_le,hap])
  have hbc : (2/3:ℝ)*a ≤ b := Nat.le_ceil _
  have hbp : 0 < (b:ℝ) := by linarith only [hbc,hap]
  have hb : 0 < b := Nat.cast_pos.mp hbp
  have hprev : ((b-1:ℕ):ℝ) ≤ (2/3:ℝ)*a := by
    rw [Nat.cast_sub hb,Nat.cast_one]
    have hh : (b:ℝ) < (2/3:ℝ)*a+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hh]
  have hscale : (n:ℝ)*((2/3:ℝ)*a) = 2*(k:ℝ)*p/3 := by
    dsimp only [a]
    field_simp
    <;> ring
  have mean (j : ℕ) (_ : 0 < j) (hj : j < b) (_ : j ≤ p) :
      (n:ℝ)*((j:ℝ)/p) ≤ 2*(k:ℝ)/3 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hpp).mpr
    have bound : (j:ℝ) ≤ (2/3:ℝ)*a := (Nat.cast_le.mpr (show j ≤ b-1 by omega)).trans hprev
    have hjn := mul_le_mul_of_nonneg_left bound hn.le
    linarith only [hjn,hscale]
  have counted := (actual_color_probability_comparison n p k b hp).2
  dsimp only at counted
  rw [accepted_probability_eq_realCount] at counted
  have base := (baselinePairs_probability_bounds (n:=n) hb hb_le).2
  have marks := color_short_load_budget n p k b hp mean
  have fraction := counted.trans (add_le_add base marks)
  have hbase : a * (1/(b:ℝ)) ≤ 3/2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ hbp).mpr
    linarith only [hbc]
  have herr := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hprev (exp_pos (-(k:ℝ)/15)).le) hap.le
  have total := mul_le_mul_of_nonneg_left fraction hap.le
  change a*(realCount n p k/(p:ℝ)^n) ≤ _
  nlinarith only [hbase,herr,total]

/-- The original acceptance bound for both old-row and residual color samples. -/
theorem intermediate_acceptance_upper {n p k : ℕ} (hp : 0 < p) (hk : 0 < k) (hkn : k ≤ n) :
    let a := (k:ℝ)*p/n
    (52*p ≤ n → realCount n p k/(p:ℝ)^n ≤ (151/100)/a) ∧
    (45*p ≤ n → realCount n p k/(p:ℝ)^n ≤ (38/25)/a) := by
  let a := (k:ℝ)*p/n
  let μ := (n:ℝ)/p
  let f := realCount n p k/(p:ℝ)^n
  change (52*p ≤ n → f ≤ (151/100)/a) ∧ (45*p ≤ n → f ≤ (38/25)/a)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (hk.trans_le hkn)
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have ha : 0 < a := by dsimp [a]; positivity
  have f1 : f ≤ 1 := (div_le_one (by positivity)).mpr (realCount_bounds n p k).2
  by_cases lower : 3/2 ≤ a
  · have raw := intermediate_scaled_acceptance hp hk hkn lower
    have loss := intermediate_short_orbit_two_budgets (μ:=μ) lower
    have eq : a*μ=(k:ℝ) := by dsimp only [a,μ]; field_simp
    rw [eq] at loss
    constructor
    · intro h
      have hm : 52 ≤ μ := (le_div_iff₀ hp').mpr (by exact_mod_cast h)
      apply (le_div_iff₀ ha).mpr
      change a*f ≤ _ at raw
      linarith only [raw,loss.1 hm]
    · intro h
      have hm : 45 ≤ μ := (le_div_iff₀ hp').mpr (by exact_mod_cast h)
      apply (le_div_iff₀ ha).mpr
      change a*f ≤ _ at raw
      linarith only [raw,loss.2 hm]
  · have bound := mul_le_mul_of_nonneg_right f1 ha.le
    constructor <;> intro _ <;> apply (le_div_iff₀ ha).mpr <;> linarith only [bound,lower]

/-- The coefficient envelope is valid throughout the near ranks of all intermediate
rows at lower size at least 624, for every admissible cutoff. -/
theorem intermediate_original_coefficient_upper {n p k : ℕ} (hn : 624 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n) (hp : 0 < p) (hrank : 4*p^2 ≤ n) :
    (enumerator n k).coeff p/(p:ℝ)^n ≤ 1 ∧
    (enumerator n k).coeff p/(p:ℝ)^n ≤ (151/100)/((k:ℝ)*p/n) := by
  have scale : 52*p ≤ n := by
    by_cases h : 13 ≤ p
    · nlinarith only [hrank,Nat.mul_le_mul_right p h]
    · omega
  have he := (original_color_acceptance_error (by omega : 0 < n) hp hk).1
  rw [sub_div] at he
  have count := sub_nonneg.mp he
  exact ⟨count.trans ((div_le_one (by positivity)).mpr (realCount_bounds n p k).2),
    count.trans ((intermediate_acceptance_upper hp (by omega) hkn).1 scale)⟩

#print axioms intermediate_acceptance_upper
#print axioms intermediate_original_coefficient_upper
end RepositoryQuotientAudit

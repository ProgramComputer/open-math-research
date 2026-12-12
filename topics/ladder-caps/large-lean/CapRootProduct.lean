import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

noncomputable section

namespace CapRootProduct

/-- The rational scalar certificate studied separately. -/
def ScalarMajorant : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    (1-x)^10 * (1+x/8)^69016 * (1+9*x/16)^18322 ≤
      (69/50 : ℝ)^20 * (1+x/3)^56538

def factor (t y : ℝ) : ℝ := 1+(t-1)*y

def pair (t y : ℝ) : ℝ := factor t y * factor t⁻¹ y

def normalizedPair (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  (P t / P 1) * (P t⁻¹ / P 1)

private theorem parameter (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ 4*y*(1-y) ∧ 4*y*(1-y) ≤ 1 := by
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) hy0) (by linarith)
  · nlinarith [sq_nonneg (2*y-1)]

private theorem pair_two (y : ℝ) : pair 2 y = 1+(4*y*(1-y))/8 := by
  unfold pair factor
  norm_num
  ring

private theorem pair_three (y : ℝ) : pair 3 y = 1+(4*y*(1-y))/3 := by
  unfold pair factor
  norm_num
  ring

private theorem pair_four (y : ℝ) : pair 4 y = 1+9*(4*y*(1-y))/16 := by
  unfold pair factor
  norm_num
  ring

private theorem factor_minus_one (y : ℝ) : factor (-1) y = 1-2*y := by
  unfold factor
  ring

private theorem factor_power (y : ℝ) :
    factor (-1) y ^ 20 = (1-4*y*(1-y)) ^ 10 := by
  rw [factor_minus_one]
  have heq : (1-2*y)^2 = 1-4*y*(1-y) := by ring
  rw [← heq, ← pow_mul]

private theorem single (h : ScalarMajorant) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    factor (-1) y ^ 20 * pair 2 y ^ 69016 * pair 4 y ^ 18322 ≤
      (69/50 : ℝ)^20 * pair 3 y ^ 56538 := by
  rw [factor_power, pair_two, pair_three, pair_four]
  exact h _ (parameter y hy0 hy1).1 (parameter y hy0 hy1).2

private theorem single_nonneg (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ factor (-1) y ^ 20 * pair 2 y ^ 69016 * pair 4 y ^ 18322 := by
  rw [factor_power, pair_two, pair_four]
  obtain ⟨ha, hb⟩ := parameter y hy0 hy1
  exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    (pow_nonneg (by linarith) _)

private theorem factors_multiset {ι : Type*} (h : ScalarMajorant)
    (m : Multiset ι) (y : ι → ℝ) (hy : ∀ i ∈ m, y i ∈ Set.Icc (0 : ℝ) 1) :
    (m.map (fun i => factor (-1) (y i))).prod^20 *
      (m.map (fun i => pair 2 (y i))).prod^69016 *
      (m.map (fun i => pair 4 (y i))).prod^18322 ≤
      (69/50 : ℝ)^(20*m.card) * (m.map (fun i => pair 3 (y i))).prod^56538 := by
  have hp := Multiset.prod_map_le_prod_map₀ (s := m)
    (fun i => factor (-1) (y i) ^ 20 * pair 2 (y i) ^ 69016 * pair 4 (y i) ^ 18322)
    (fun i => (69/50 : ℝ)^20 * pair 3 (y i) ^ 56538)
    (fun i hi => single_nonneg (y i) (hy i hi).1 (hy i hi).2)
    (fun i hi => single h (y i) (hy i hi).1 (hy i hi).2)
  simpa only [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const',
    Multiset.prod_replicate, ← pow_mul, Nat.mul_comm] using hp

open Polynomial

private theorem normalized_factorization {p : ℝ[X]} (hs : p.Splits)
    (hnegative : ∀ r ∈ p.roots, r < 0) (hunit : p.eval 1 ≠ 0) (t : ℝ) :
    p.eval t / p.eval 1 =
      (p.roots.map (fun r => factor t (1/(1-r)))).prod := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact hunit (by simp)
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  rw [hs.eval_eq_prod_roots t, hs.eval_eq_prod_roots 1, mul_div_mul_left _ _ hl,
    ← Multiset.prod_map_div]
  congr 1
  apply Multiset.map_congr rfl
  intro r hr
  have hr0 := hnegative r hr
  have hd : 1-r ≠ 0 := by linarith
  unfold factor
  field_simp
  ring

/-- Apply the scalar certificate to a split polynomial with only negative roots.
The degree in the exponent counts multiplicity. -/
theorem normalized_polynomial_obstruction (h : ScalarMajorant) {p : ℝ[X]}
    (hs : p.Splits) (hnegative : ∀ r ∈ p.roots, r < 0) (hunit : p.eval 1 ≠ 0) :
    (p.eval (-1) / p.eval 1)^20 *
      normalizedPair p.eval 2 ^ 69016 * normalizedPair p.eval 4 ^ 18322 ≤
      (69/50 : ℝ)^(20*p.natDegree) * normalizedPair p.eval 3 ^ 56538 := by
  have hy (r : ℝ) (hr : r ∈ p.roots) : 1/(1-r) ∈ Set.Icc (0 : ℝ) 1 := by
    have hr0 := hnegative r hr
    have hd : 0 < 1-r := by linarith
    refine ⟨div_nonneg (by norm_num) hd.le, ?_⟩
    exact (div_le_one hd).mpr (by linarith)
  have hf := normalized_factorization hs hnegative hunit
  have hpair (t : ℝ) :
      normalizedPair p.eval t = (p.roots.map (fun r => pair t (1/(1-r)))).prod := by
    simp only [normalizedPair, hf, pair, Multiset.prod_map_mul]
  rw [hpair, hpair, hpair, hf, hs.natDegree_eq_card_roots]
  exact factors_multiset h p.roots (fun r => 1/(1-r)) hy

def evaluationPair (P : ℝ → ℝ) (t : ℝ) : ℝ := P t * P t⁻¹

private theorem normalizedPair_eq (P : ℝ → ℝ) (t : ℝ) :
    normalizedPair P t = evaluationPair P t / (P 1)^2 := by
  rw [normalizedPair, evaluationPair, div_mul_div_comm, pow_two]

private theorem remove_denominators_add {A B a : ℝ} {m k : ℕ} (ha : 0 < a)
    (h : A / a^(m+k) ≤ B / a^m) :
    A ≤ a^k * B := by
  rw [pow_add, ← div_div] at h
  have hab := (div_le_iff₀ (pow_pos ha k)).mp h
  have hre : B / a^m * a^k = (a^k * B) / a^m := by
    rw [mul_comm (B / _) _, mul_div_assoc]
  rw [hre] at hab
  exact (div_le_div_iff_of_pos_right (pow_pos ha m)).mp hab

private theorem remove_denominators {A B a : ℝ} (ha : 0 < a)
    (h : A / a^174696 ≤ B / a^113076) :
    A ≤ a^61620 * B :=
  remove_denominators_add (m := 113076) (k := 61620) ha h

set_option maxRecDepth 10000 in
/-- The root bound with all denominators cleared, for direct use with upper and
lower bounds on the positive evaluations of the polynomial. -/
theorem polynomial_obstruction (h : ScalarMajorant) {p : ℝ[X]}
    (hs : p.Splits) (hnegative : ∀ r ∈ p.roots, r < 0) (hunit : 0 < p.eval 1) :
    p.eval (-1)^20 *
      evaluationPair p.eval 2 ^ 69016 * evaluationPair p.eval 4 ^ 18322 ≤
      p.eval 1 ^ 61620 * ((69/50 : ℝ)^(20*p.natDegree) * evaluationPair p.eval 3 ^ 56538) := by
  have hp := normalized_polynomial_obstruction h hs hnegative hunit.ne'
  have pair_pow (t : ℝ) (k : ℕ) :
      normalizedPair p.eval t ^ k = evaluationPair p.eval t ^ k / p.eval 1 ^ (2*k) := by
    rw [normalizedPair_eq, div_pow, ← pow_mul]
  rw [pair_pow, pair_pow, pair_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
    ← pow_add, ← pow_add, ← mul_div_assoc] at hp
  exact remove_denominators hunit hp

end CapRootProduct

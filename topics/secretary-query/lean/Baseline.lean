import Eight

noncomputable section
namespace Query
open Finset

def uniformPart (r : ℕ) : ℝ := p*q^r * (1/(r:ℝ))

def base (n : ℕ) : ℝ :=
  (∑ r ∈ range n, uniformPart r) + q^n * (1/(n:ℝ))

theorem prob_nonneg (r : ℕ) : 0 ≤ p*q^r :=
  mul_nonneg pp.le (pow_nonneg qp.le r)

theorem decreasing {n : ℕ} (hn : 1 ≤ n) : base (n+1) ≤ base n := by
  unfold base
  rw [sum_range_succ,add_assoc,pow_succ,Nat.cast_add,Nat.cast_one]
  apply add_le_add le_rfl
  have c : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have h := one_div_le_one_div_of_le c (show (n:ℝ) ≤ n+1 by linarith)
  have g := mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg qp.le n) qp.le)
  exact le_trans (add_le_add le_rfl g) (by apply le_of_eq; unfold uniformPart p q; ring)

theorem down {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) : base m ≤ base n := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (decreasing (hn.trans hk)).trans ih

theorem truncate {n : ℕ} (hn : 1 ≤ n) :
    (∑ r ∈ range 23, uniformPart r) ≤ base n := by
  have a (k : ℕ) : 0 ≤ q^k * (1/(k:ℝ)) := by
    have := qp
    positivity
  rcases le_total n 23 with h|h
  · exact (le_add_of_nonneg_right (a 23)).trans (down hn h)
  refine le_trans ?_ (le_add_of_nonneg_right (a n))
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  intro i _ _
  exact mul_nonneg (prob_nonneg _) (by positivity)

set_option maxHeartbeats 1600000 in
theorem small_num : (9197:ℝ)/25000 ≤ base 8 := by
  norm_num [base,uniformPart,p,q,sum_range_succ]

set_option maxHeartbeats 4000000 in
theorem large_num : (9197:ℝ)/25000 ≤
    (∑ r ∈ range 23, uniformPart r) + p*q^6/4332 := by
  norm_num [uniformPart,p,q,sum_range_succ]

end Query
end

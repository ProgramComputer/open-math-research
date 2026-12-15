import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

open Finset

namespace Blocks

/-- If absolute values increase at least fourfold up to the distinguished index `n`
and decrease at least fourfold afterwards, all other terms jointly contribute
at most two thirds of the absolute value of the distinguished term. -/
private theorem dominated_remainder (u : ℕ → ℝ) (n m : ℕ) (hnm : n ≤ m)
    (hl : ∀ i, i < n → 4 * |u i| ≤ |u (i+1)|)
    (hr : ∀ i, n ≤ i → i < m → 4 * |u (i+1)| ≤ |u i|) :
    3 * |(∑ i ∈ range (m+1), u i) - u n| ≤ 2 * |u n| := by
  have left : 3 * |∑ i ∈ range n, u i| ≤ |u n| := by
    clear hr hnm
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      linarith only [abs_add_le (∑ i ∈ range k, u i) (u k),
        ih (fun i hi => hl i (Nat.lt_succ_of_lt hi)), hl k (Nat.lt_succ_self k)]
  have both : 3 * |(∑ i ∈ range (m+1), u i) - u n| + |u m| ≤ 2 * |u n| := by
    induction m, hnm using Nat.le_induction with
    | base =>
      rw [sum_range_succ, add_sub_cancel_right]
      linarith only [left]
    | succ k hk ih =>
      rw [sum_range_succ, add_sub_right_comm]
      linarith only [abs_add_le ((∑ i ∈ range (k+1), u i) - u n) (u (k+1)),
        ih (fun i hi h => hr i hi (Nat.lt_succ_of_lt h)), hr k hk (Nat.lt_succ_self k)]
  linarith only [both, abs_nonneg (u m)]

/-- At the positive sample of index `i+1`, the term of degree `i+1`
has four times the magnitude of the term of degree `i`. -/
private noncomputable def sample (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => 4 * (a i : ℝ) / (a (i+1) : ℝ)

private theorem sample_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ sample a n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

private theorem sample_step (a : ℕ → ℕ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i)
    (hg : ∀ i, i+2 ≤ m → 16 * a i * a (i+2) < a (i+1)^2)
    (n : ℕ) (hn : n < m) : 16 * sample a n < sample a (n+1) := by
  have hpos (i : ℕ) (hi : i ≤ m) : 0 < (a i : ℝ) := Nat.cast_pos.mpr (ha i hi)
  cases n with
  | zero =>
    rw [sample, mul_zero, sample]
    exact div_pos (mul_pos (by norm_num) (hpos 0 (Nat.zero_le _))) (hpos 1 hn)
  | succ i =>
    have h : 16 * (a i : ℝ) * a (i+2) < (a (i+1) : ℝ)^2 := by
      exact_mod_cast hg i hn
    rw [sample, sample, ← mul_div_assoc,
      div_lt_div_iff₀ (hpos (i+1) (Nat.le_of_lt hn)) (hpos (i+2) hn)]
    linarith only [h]

private theorem sample_le (a : ℕ → ℕ) (m : ℕ)
    (hs : ∀ n, n < m → 16 * sample a n < sample a (n+1))
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : sample a i ≤ sample a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    linarith only [sample_nonneg a k, hs k hj, ih (Nat.le_of_succ_le hj)]

private theorem sample_sign (a : ℕ → ℕ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i)
    (hs : ∀ n, n < m → 16 * sample a n < sample a (n+1))
    (n : ℕ) (hn : n ≤ m) :
    0 < (-1 : ℝ)^n * ∑ i ∈ range (m+1), (a i : ℝ) * (-sample a n)^i := by
  let x := sample a n
  let u (i : ℕ) := (a i : ℝ) * (-x)^i
  have hx : 0 ≤ x := sample_nonneg a n
  have hpos (i : ℕ) (hi : i ≤ m) : 0 < (a i : ℝ) := Nat.cast_pos.mpr (ha i hi)
  have hu (i : ℕ) : |u i| = (a i : ℝ) * x^i := by
    dsimp [u]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_of_nonneg hx]
  have hl (i : ℕ) (hi : i < n) : 4 * |u i| ≤ |u (i+1)| := by
    have h : 4 * (a i : ℝ) / a (i+1) ≤ x := sample_le a m hs (i+1) n hi hn
    have hc := (div_le_iff₀ (hpos (i+1) (le_trans hi hn))).mp h
    rw [hu, hu, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hx i)]
  have hr (i : ℕ) (hi : n ≤ i) (him : i < m) : 4 * |u (i+1)| ≤ |u i| := by
    have h : 16 * x ≤ 4 * (a i : ℝ) / a (i+1) :=
      (hs n (lt_of_le_of_lt hi him)).le.trans
        (sample_le a m hs (n+1) (i+1) (Nat.succ_le_succ hi) him)
    have hc := (le_div_iff₀ (hpos (i+1) him)).mp h
    rw [hu, hu, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hx i)]
  have hpow : 0 < x^n := by
    by_cases hn0 : n = 0
    · rw [hn0, pow_zero]
      exact one_pos
    · have hn' : 0 < n := Nat.pos_of_ne_zero hn0
      have h : 0 < x :=
        (show 0 < sample a 1 by simpa [sample] using hs 0 (lt_of_lt_of_le hn' hn)).trans_le
          (sample_le a m hs 1 n hn' hn)
      exact pow_pos h n
  have hun : 0 < |u n| := (hu n).symm ▸ mul_pos (hpos n hn) hpow
  have hmain : (-1 : ℝ)^n * u n = |u n| := by
    rw [hu]
    dsimp [u]
    rw [mul_left_comm, ← mul_pow, neg_one_mul, neg_neg]
  have hrem : |(-1 : ℝ)^n * ((∑ i ∈ range (m+1), u i) - u n)| < |u n| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    linarith only [dominated_remainder u n m hn hl hr, hun]
  change 0 < (-1 : ℝ)^n * ∑ i ∈ range (m+1), u i
  linarith only [(abs_lt.mp hrem).1, hmain]

/-- A positive coefficient sequence with the factor-16 separation has
`m` distinct negative roots. We list their magnitudes in increasing order. -/
theorem many_roots (a : ℕ → ℕ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i)
    (hg : ∀ i, i+2 ≤ m → 16 * a i * a (i+2) < a (i+1)^2) :
    ∃ x : Fin m → ℝ, StrictMono x ∧
      ∀ j, 0 < x j ∧ (∑ i ∈ range (m+1), (a i : ℝ) * (-x j)^i) = 0 := by
  let f (t : ℝ) := ∑ i ∈ range (m+1), (a i : ℝ) * (-t)^i
  have hc : Continuous f :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_id.neg.pow i)
  have hs := sample_step a m ha hg
  have hsign := sample_sign a m ha hs
  have hroot (j : Fin m) :
      ∃ t ∈ Set.Ioo (sample a j) (sample a (j.val+1)), f t = 0 := by
    let g (t : ℝ) := (-1 : ℝ)^j.val * f t
    have hgc : Continuous g := continuous_const.mul hc
    have hl : 0 < g (sample a j) := hsign j j.isLt.le
    have hr : g (sample a (j.val+1)) < 0 := by
      have h : 0 < (-1 : ℝ)^(j.val+1) * f (sample a (j.val+1)) :=
        hsign (j.val+1) j.isLt
      rw [pow_succ, mul_neg_one, neg_mul, neg_pos] at h
      exact h
    have hj := sample_le a m hs j.val (j.val+1) (Nat.le_succ _) j.isLt
    obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' hj hgc.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (g (sample a (j.val+1))) (g (sample a j)) from ⟨hr, hl⟩)
    exact ⟨t, ht, (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))⟩
  choose x hx hx0 using hroot
  refine ⟨x, ?_, fun j => ⟨lt_of_le_of_lt (sample_nonneg a j) (hx j).1, hx0 j⟩⟩
  intro j k hjk
  exact (hx j).2.trans ((sample_le a m hs (j.val+1) k.val hjk k.isLt.le).trans_lt (hx k).1)

end Blocks

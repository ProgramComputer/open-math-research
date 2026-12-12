import SignedRows
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open scoped Classical

namespace SignedRows
open LadderMark Polynomial

def rowTail (s n : ℕ) : ℝ :=
  (markedU (-1 : ℝ) n).eval 1 - ∑ k ∈ Finset.range (s+1), (markedU (-1 : ℝ) n).coeff k

private theorem eval_one_eq_sum_range (p : ℝ[X]) (N : ℕ) (hN : p.natDegree < N) :
    p.eval 1 = ∑ k ∈ Finset.range N, p.coeff k := by
  rw [eval_eq_sum,Polynomial.sum_def]
  simp only [one_pow,mul_one]
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_range.mpr ((le_natDegree_of_mem_supp k hk).trans_lt hN)
  · intro k _ hk
    simpa [mem_support_iff] using hk

private theorem coeff_div_le {c B : ℝ} {p : ℝ[X]} {k : ℕ} (hc : 0 < c)
    (h : |p.coeff k| * c^k ≤ B) : |p.coeff k| ≤ B * (1/c)^k := by
  rw [div_pow,one_pow, mul_one_div,le_div_iff₀ (pow_pos hc _)]
  exact h

theorem tail_bound {p : ℝ[X]} {c B : ℝ} (hc : 1 < c) (hB : 0 ≤ B)
    (h : ∀ k, |p.coeff k| * c^k ≤ B) (s : ℕ) :
    |p.eval 1 - ∑ k ∈ Finset.range (s+1), p.coeff k| ≤ B / (c-1) * (1/c)^s := by
  let N := max s p.natDegree
  let q : ℝ := 1/c
  have hc₀ : 0 < c := by linarith
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := by dsimp [q]; rw [div_lt_iff₀ hc₀,one_mul]; exact hc
  have hN : N+1 = (s+1) + (N-s) := by dsimp [N]; omega
  have hEval := eval_one_eq_sum_range p (N+1) (by dsimp [N]; omega)
  rw [hN, Finset.sum_range_add] at hEval
  rw [hEval,add_sub_cancel_left]
  have hGeom : Summable (fun i : ℕ => (B * q^(s+1)) * q^i) :=
    (summable_geometric_of_lt_one hq₀ hq₁).mul_left _
  calc
    _ ≤ ∑ i ∈ Finset.range (N-s), |p.coeff (s+1+i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (N-s), (B*q^(s+1))*q^i := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc,← pow_add]
      exact coeff_div_le hc₀ (h _)
    _ ≤ ∑' i : ℕ, (B*q^(s+1))*q^i :=
      hGeom.sum_le_tsum _ (fun i _ => by positivity)
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hq₀ hq₁,pow_succ]
      dsimp [q]
      have he : (1 - 1/c) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq₁)
      field_simp

theorem weighted_bound {c C L : ℝ} (hc : 1 < c) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : ∀ n k, |(markedU (-1 : ℝ) n).coeff k| * c^k ≤ C * L^(n+1))
    (s n : ℕ) :
    |rowTail s n| / (23:ℝ)^(n+1) ≤ (C/(c-1)*(1/c)^s)*(L/23)^(n+1) := by
  have hb := tail_bound hc (mul_nonneg hC (pow_nonneg hL (n+1))) (h n) s
  unfold rowTail
  calc
    _ ≤ ((C*L^(n+1))/(c-1)*(1/c)^s) / (23:ℝ)^(n+1) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = (C/(c-1)*(1/c)^s)*L^(n+1)/(23:ℝ)^(n+1) := by
      congr 1
      ring
    _ = _ := by rw [div_pow L 23 (n+1), mul_div_assoc]

theorem summable_geom_bound {f : ℕ → ℝ} {a q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (h : ∀ n, |f n| ≤ a * q^(n+1)) : Summable f := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hq₀ hq₁).mul_left (a*q))
  intro n
  rw [Real.norm_eq_abs]
  simpa only [pow_succ',← mul_assoc] using h n

end SignedRows

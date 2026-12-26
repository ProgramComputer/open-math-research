import KLinear
import KSepGeometry
import KTail
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Finite quadrature at a contact polynomial

The contact polynomial q has zero value at the origin and passes all
grid tests. A large positive multiple can therefore be added to any f
without changing f(0) or decreasing any test. Through the degree of q,
this corrects every test beyond a fixed initial segment. Finite separation
on the segment then produces a probability distribution on its nodes.
-/

noncomputable section
open Polynomial Filter
open scoped Topology

namespace Threshold
namespace Quadrature

variable {r : ℝ} {q : ℝ[X]} {d K : ℕ}

/-- The same power of i works for every polynomial through degree d.
In particular the limit is zero for smaller degrees. -/
private lemma test_limit (hr : 0 < r) (f : ℝ[X]) (hf : f.natDegree ≤ d) :
    Tendsto (fun i : ℕ => cell r i 1 f / (i : ℝ) ^ d) atTop (𝓝 (f.coeff d)) :=
  scaled_lim hr tendsto_const_nhds tendsto_id 1 d f hf

private lemma positive_tail (hr : 0 < r) (f : ℝ[X]) (hf : f.natDegree ≤ d)
    (hc : 0 < f.coeff d) : ∀ᶠ i : ℕ in atTop, 0 < cell r i 1 f := by
  filter_upwards [(test_limit hr f hf).eventually (lt_mem_nhds hc)] with i hi
  exact ((div_pos_iff.mp hi).resolve_right
    (fun hn => (pow_nonneg (Nat.cast_nonneg i) d).not_gt hn.2)).1

/-- Fix a cutoff K after which the test for q is positive. For every f
we can make all tests beyond K nonnegative by adding a multiple of q.
First correct the leading coefficient, then handle the finite gap. -/
private lemma correct_tail (hr : 0 < r) (hl : 0 < q.leadingCoeff)
    (ht : ∀ i : ℕ, K ≤ i → 0 < cell r i 1 q)
    (f : ℝ[X]) (hf : f.natDegree ≤ q.natDegree) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i : ℕ, K ≤ i → 0 ≤ cell r i 1 (f + b • q) := by
  obtain ⟨a, ha, ha'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_gt_atTop (-(f.coeff q.natDegree) / q.leadingCoeff))).exists
  have hc : 0 < (f + a • q).coeff q.natDegree := by
    rw [coeff_add, ← C_mul', coeff_C_mul]
    change 0 < f.coeff q.natDegree + a * q.leadingCoeff
    linarith [(div_lt_iff₀ hl).mp ha']
  have hd : (f + a • q).natDegree ≤ q.natDegree :=
    (natDegree_add_le _ _).trans (max_le hf (natDegree_smul_le _ _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (positive_tail hr _ hd hc)
  obtain ⟨b, hb, hmid⟩ : ∃ b : ℝ, a ≤ b ∧ ∀ i ∈ Set.Icc K N,
      0 ≤ cell r i 1 f + b * cell r i 1 q := by
    apply Filter.Eventually.exists (f := atTop)
    refine (eventually_ge_atTop a).and ?_
    rw [eventually_all_finite (Set.finite_Icc K N)]
    intro i hi
    filter_upwards [eventually_ge_atTop (-cell r i 1 f / cell r i 1 q)] with b hb
    exact neg_le_iff_add_nonneg'.mp ((div_le_iff₀ (ht i hi.1)).mp hb)
  refine ⟨b, ha.trans hb, fun i hi => ?_⟩
  rw [cell_add, cell_smul]
  rcases le_total i N with h | h
  · exact hmid i ⟨hi, h⟩
  have hpos := (hN i h).le
  rw [cell_add, cell_smul] at hpos
  exact hpos.trans (add_le_add_right (mul_le_mul_of_nonneg_right hb (ht i hi).le) _)

/-- The cutoff depends only on q, even though the correcting multiple
may depend on f. Including node zero ensures a nonempty finite set. -/
private theorem truncate (hr : 0 < r) (hne : q ≠ 0) (hz : q.eval 0 = 0)
    (hg : ∀ i : ℕ, 0 ≤ cell r i 1 q)
    (hL : ∀ f : ℝ[X], f.natDegree ≤ q.natDegree →
      (∀ i : ℕ, 0 ≤ cell r i 1 f) → 0 ≤ f.eval 0) :
    ∃ K : ℕ, ∀ f : ℝ[X], f.natDegree ≤ q.natDegree →
      (∀ i : Fin (K+1), 0 ≤ cell r i.val 1 f) → 0 ≤ f.eval 0 := by
  have hl : 0 < q.leadingCoeff := by
    apply lt_of_le_of_ne _ (leadingCoeff_ne_zero.mpr hne).symm
    apply ge_of_tendsto (test_limit hr q le_rfl)
    exact Eventually.of_forall fun i => div_nonneg (hg i) (pow_nonneg (Nat.cast_nonneg i) _)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (positive_tail hr q le_rfl hl)
  refine ⟨K, fun f hf hfin => ?_⟩
  obtain ⟨b, hb, htail⟩ := correct_tail hr hl hK f hf
  have hd : (f + b • q).natDegree ≤ q.natDegree :=
    (natDegree_add_le _ _).trans (max_le hf (natDegree_smul_le _ _))
  have hgrid (i : ℕ) : 0 ≤ cell r i 1 (f + b • q) := by
    rcases le_total K i with hi | hi
    · exact htail i hi
    rw [cell_add, cell_smul]
    exact add_nonneg (hfin ⟨i, Nat.lt_succ_of_le hi⟩) (mul_nonneg hb (hg i))
  simpa only [← C_mul', eval_add, eval_mul, eval_C, hz, mul_zero, add_zero] using
    hL _ hd hgrid

/-- Positive powers suffice as coordinates, since the constant equation
is exactly the total mass condition. -/
private def basisSum (x : Fin d → ℝ) : ℝ[X] :=
  ∑ m, x m • (X ^ (m.val+1) : ℝ[X])

private lemma basis_degree (x : Fin d → ℝ) : (basisSum x).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [basisSum, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m _
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_smul_le _ _).trans_lt
    (by rw [natDegree_X_pow]; exact lt_of_le_of_lt m.isLt hn))

private lemma basis_zero (x : Fin d → ℝ) : (basisSum x).eval 0 = 0 := by
  simp [basisSum, eval_finsetSum, ← C_mul']

private def moment (r : ℝ) (i : Fin (K+1)) (m : Fin d) : ℝ :=
  cell r i.val 1 (X ^ (m.val+1))

private lemma basis_tests (r : ℝ) (x : Fin d → ℝ) (i : Fin (K+1)) :
    cell r i.val 1 (basisSum x) = ∑ m, x m * moment r i m := by
  simp only [basisSum, cell_sum, cell_smul, moment]

private lemma test_const (r : ℝ) (i : ℕ) (c : ℝ) : cell r i 1 (C c) = c := by
  change (T r (C c)).eval (i : ℝ) = c
  simp [T]

/-- A separating polynomial has zero constant term and strictly positive
tests on the finite set. Subtracting the least test gives a contradiction
to positivity while preserving all the weak inequalities. -/
private theorem weights (r : ℝ)
    (h : ∀ f : ℝ[X], f.natDegree ≤ d →
      (∀ i : Fin (K+1), 0 ≤ cell r i.val 1 f) → 0 ≤ f.eval 0) :
    ∃ w : Fin (K+1) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ m : Fin d, (∑ i, w i * moment r i m) = 0 := by
  by_contra bad
  obtain ⟨x, _, hx⟩ := finite_separator (0 : Fin (K+1)) (moment (d := d) r) bad
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (K+1) => cell r i.val 1 (basisSum x)) Finset.univ_nonempty
  let δ := cell r j.val 1 (basisSum x)
  have hδ : 0 < δ := by
    unfold δ
    rw [basis_tests r x j]
    exact hx j
  have hd : (basisSum x - C δ).natDegree ≤ d := by
    rw [natDegree_sub_C]
    exact basis_degree x
  have ht (i : Fin (K+1)) : 0 ≤ cell r i.val 1 (basisSum x - C δ) := by
    change 0 ≤ (T r (basisSum x - C δ)).eval (i.val : ℝ)
    rw [T_sub, eval_sub]
    change 0 ≤ cell r i.val 1 (basisSum x) - cell r i.val 1 (C δ)
    rw [test_const]
    exact sub_nonneg.mpr (hj i (Finset.mem_univ i))
  have hv := h _ hd ht
  rw [eval_sub, basis_zero, eval_C] at hv
  exact hδ.not_ge (sub_nonneg.mp hv)

/-- Recover the constant and use linearity to integrate every polynomial
in the given degree range. -/
private theorem sum_tests {w : Fin (K+1) → ℝ} (hw : (∑ i, w i) = 1)
    (hm : ∀ m : Fin d, (∑ i, w i * moment r i m) = 0)
    (f : ℝ[X]) (hf : f.natDegree ≤ d) :
    (∑ i, w i * cell r i.val 1 f) = f.eval 0 := by
  let x := fun m : Fin d => f.coeff (m.val+1)
  have he : f = basisSum x + C (f.eval 0) := by
    calc
      _ = ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i :=
        f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf)
      _ = _ := by
        rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range]
        simp only [basisSum, x, pow_zero, mul_one, coeff_zero_eq_eval_zero, C_mul']
  have ht (i : Fin (K+1)) :
      cell r i.val 1 f = (∑ m, x m * moment r i m) + f.eval 0 := by
    conv_lhs => rw [he]
    rw [cell_add, test_const, basis_tests]
  simp only [ht, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  suffices (∑ i, w i * ∑ m, x m * moment r i m) = 0 by rw [this, zero_add]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun m _ => by
    simp_rw [mul_left_comm (w _) (x m), ← Finset.mul_sum, hm, mul_zero]

end Quadrature

/-- A contact on the nonnegative integer grid gives an exact finite
quadrature through its degree. Node zero is available to the formula. -/
theorem grid_quadrature {r : ℝ} {q : ℝ[X]} (hr : 0 < r) (hne : q ≠ 0)
    (hz : q.eval 0 = 0) (hg : ∀ i : ℕ, 0 ≤ (T r q).eval (i : ℝ))
    (hL : ∀ f : ℝ[X], f.natDegree ≤ q.natDegree →
      (∀ i : ℕ, 0 ≤ (T r f).eval (i : ℝ)) → 0 ≤ f.eval 0) :
    ∃ (k : ℕ) (w : Fin k → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ f : ℝ[X], f.natDegree ≤ q.natDegree →
        (∑ i, w i * (T r f).eval (i.val : ℝ)) = f.eval 0 := by
  obtain ⟨K, hK⟩ := Quadrature.truncate hr hne hz hg hL
  obtain ⟨w, hw, hsum, hm⟩ := Quadrature.weights r hK
  exact ⟨K+1, w, hw, hsum, Quadrature.sum_tests hsum hm⟩

end Threshold

import KLinear
import KDiv
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Raising a weak separator to any prescribed odd degree

Multiplying twice by `X - A` preserves the stage inequalities through lag
`A`. Choose `A` so that all stages of the original polynomial are positive
beyond this lag. The product is also eventually positive at every stage.
Adding a large multiple of the original polynomial corrects the finitely
many intermediate lags without changing the new degree.
-/

noncomputable section
open Polynomial Filter

namespace Threshold

/-- The zeroth stage tests the polynomial itself at every positive integer. -/
theorem weak_lead {s : ℕ} {r : ℝ} {q : ℝ[X]} (hw : Weak s r q) (hne : q ≠ 0) :
    0 < q.leadingCoeff := by
  apply lt_of_le_of_ne _ (leadingCoeff_ne_zero.mpr hne).symm
  apply ge_of_tendsto (q.tendsTo_atTop_div_nhds_leadingCoeff.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
  exact div_nonneg (hw.2 i hi 0 (Nat.zero_le s)) (pow_nonneg (Nat.cast_nonneg i) _)

private lemma iter_top (r : ℝ) (j : ℕ) (q : ℝ[X]) :
    ((T r)^[j] q).leadingCoeff = q.leadingCoeff ∧ ((T r)^[j] q).natDegree = q.natDegree := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize (T r)^[j] q = g at ih ⊢
    by_cases hg : g = 0
    · simpa [T, hg] using ih
    have hd : (C r⁻¹ * derivative g).degree < g.degree := by
      rw [C_mul']
      exact (degree_smul_le _ _).trans_lt (degree_derivative_lt hg)
    exact ⟨(leadingCoeff_sub_of_degree_lt hd).trans ih.1,
      (natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hd)).trans ih.2⟩

lemma iter_lead (r : ℝ) (j : ℕ) (q : ℝ[X]) :
    ((T r)^[j] q).leadingCoeff = q.leadingCoeff := (iter_top r j q).1

lemma iter_natDegree (r : ℝ) (j : ℕ) (q : ℝ[X]) :
    ((T r)^[j] q).natDegree = q.natDegree := (iter_top r j q).2

/-- All finitely many stages have the same positive leading coefficient. -/
lemma cells_eventually_pos (s : ℕ) (r : ℝ) {q : ℝ[X]} (hl : 0 < q.leadingCoeff) :
    ∀ᶠ i : ℕ in atTop, ∀ j ∈ Set.Iic s, 0 < cell r i j q := by
  rw [eventually_all_finite (Set.finite_Iic s)]
  intro j _
  have hp : 0 < ((T r)^[j] q).leadingCoeff := by rwa [iter_lead]
  have ht := ((T r)^[j] q).tendsTo_atTop_div_nhds_leadingCoeff.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (lt_mem_nhds hp)] with i hi
  exact (div_pos_iff.mp hi).resolve_right (fun hn =>
    (pow_nonneg (Nat.cast_nonneg i) _).not_gt hn.2) |>.1

/-- At lags at most `A`, each multiplication by `X - A` reverses the weak
signs. This includes the equality case `i = A`. -/
private lemma square_before {s i A : ℕ} {r : ℝ} {q : ℝ[X]} (hr : 0 < r)
    (hw : Weak s r q) (hi : 1 ≤ i) (hia : i ≤ A) (j : ℕ) (hj : j ≤ s) :
    0 ≤ cell r i j ((X - C (A : ℝ)) * ((X - C (A : ℝ)) * q)) := by
  have hd : (i : ℝ) - A ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hia)
  have hnonpos (k : ℕ) (hk : k ≤ s) : cell r i k ((X - C (A : ℝ)) * q) ≤ 0 := by
    cases k with
    | zero =>
      rw [cell_zero_stage, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_nonpos_of_nonpos_of_nonneg hd (hw.2 i hi 0 hk)
    | succ k =>
      rw [cell_linear]
      exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hd (hw.2 i hi _ hk)).trans
        (mul_nonneg (by positivity) (hw.2 i hi k (Nat.le_of_succ_le hk))))
  cases j with
  | zero =>
    rw [cell_zero_stage, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_nonneg_of_nonpos_of_nonpos hd (hnonpos 0 hj)
  | succ j =>
    rw [cell_linear]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (hnonpos j (Nat.le_of_succ_le hj))).trans
      (mul_nonneg_of_nonpos_of_nonpos hd (hnonpos _ hj)))

/-- On a finite range of lags where `q` is strictly positive at every
stage, one coefficient suffices to correct all the inequalities for `f`. -/
private lemma correct_middle {s A K : ℕ} {r : ℝ} {q : ℝ[X]} (f : ℝ[X])
    (hA : ∀ i ≥ A, ∀ j ∈ Set.Iic s, 0 < cell r i j q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ∈ Set.Icc A K, ∀ j ∈ Set.Iic s,
      0 ≤ cell r i j f + B * cell r i j q := by
  apply Filter.Eventually.exists (f := atTop)
  refine (eventually_ge_atTop 0).and ?_
  rw [eventually_all_finite (Set.finite_Icc A K)]
  intro i hi
  rw [eventually_all_finite (Set.finite_Iic s)]
  intro j hj
  have hp := hA i hi.1 j hj
  filter_upwards [eventually_ge_atTop (-cell r i j f / cell r i j q)] with B hB
  exact neg_le_iff_add_nonneg'.mp ((div_le_iff₀ hp).mp hB)

/-- Raise the degree by two using the multiplier `(X - A)^2 + B`. -/
theorem lift_two {s : ℕ} {r : ℝ} {q : ℝ[X]} (hr : 0 < r) (hw : Weak s r q)
    (hl : 0 < q.leadingCoeff) :
    ∃ g : ℝ[X], Weak s r g ∧ 0 < g.leadingCoeff ∧ g.natDegree = q.natDegree + 2 := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (cells_eventually_pos s r hl)
  let L := X - C (A : ℝ)
  let f := L * (L * q)
  have hfl : 0 < f.leadingCoeff := by
    simpa only [f, L, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] using hl
  have hfd : f.natDegree = q.natDegree + 2 := by
    have hL : L ≠ 0 := X_sub_C_ne_zero _
    have hq := leadingCoeff_ne_zero.mp hl.ne'
    rw [show f = L * (L * q) from rfl, natDegree_mul hL (mul_ne_zero hL hq),
      natDegree_mul hL hq, show L.natDegree = 1 from natDegree_X_sub_C _]
    omega
  obtain ⟨K, hK⟩ := eventually_atTop.mp (cells_eventually_pos s r hfl)
  obtain ⟨B, hB, hmid⟩ := correct_middle (K := K) f hA
  have hdeg : (B • q).degree < f.degree := by
    refine (degree_smul_le B q).trans_lt (degree_lt_degree ?_)
    rw [hfd]
    omega
  refine ⟨f + B • q, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [f, hw.1, ← C_mul']
  · intro i hi j hj
    rw [cell_add, cell_smul]
    have hBq := mul_nonneg hB (hw.2 i hi j hj)
    rcases le_total i A with hia | hai
    · exact add_nonneg (square_before hr hw hi hia j hj) hBq
    rcases le_total K i with hki | hik
    · exact add_nonneg (hK i hki j hj).le hBq
    exact hmid i ⟨hai, hik⟩ j hj
  · rwa [leadingCoeff_add_of_degree_lt' hdeg]
  · rwa [natDegree_add_eq_left_of_degree_lt hdeg]

/-- Restore the requested degree at odd order. An even starting degree
requires one division before the successive quadratic multiplications. -/
theorem lift_odd {s p : ℕ} {r : ℝ} {q : ℝ[X]} (hr : 0 < r) (hw : Weak s r q)
    (hl : 0 < q.leadingCoeff) (hp : Odd p) (hd : q.natDegree ≤ p) :
    ∃ g : ℝ[X], Weak s r g ∧ 0 < g.leadingCoeff ∧ g.natDegree = p := by
  obtain ⟨f, hf, hfl, hfo, hfd⟩ :
      ∃ f : ℝ[X], Weak s r f ∧ 0 < f.leadingCoeff ∧ Odd f.natDegree ∧ f.natDegree ≤ p := by
    rcases Nat.even_or_odd q.natDegree with he | ho
    · obtain ⟨f, hf, hfl, hfd⟩ := reduce_even hr hw hl he
      rw [Nat.even_iff] at he
      refine ⟨f, hf, hfl, ?_, by omega⟩
      rw [Nat.odd_iff]
      omega
    · exact ⟨q, hw, hl, ho, hd⟩
  have he : Even (p - f.natDegree) := by
    rw [Nat.odd_iff] at hp hfo
    rw [Nat.even_iff]
    omega
  obtain ⟨n, hn⟩ := even_iff_exists_two_mul.mp he
  have lifts (m : ℕ) :
      ∃ g : ℝ[X], Weak s r g ∧ 0 < g.leadingCoeff ∧ g.natDegree = f.natDegree + 2 * m := by
    induction m with
    | zero => exact ⟨f, hf, hfl, by simp⟩
    | succ m ih =>
      obtain ⟨g, hg, hgl, hgd⟩ := ih
      obtain ⟨u, hu, hul, hud⟩ := lift_two hr hg hgl
      exact ⟨u, hu, hul, by omega⟩
  obtain ⟨g, hg, hgl, hgd⟩ := lifts n
  exact ⟨g, hg, hgl, by omega⟩

end Threshold

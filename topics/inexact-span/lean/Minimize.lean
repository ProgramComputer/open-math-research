import OracleBasic
import Mathlib.Tactic.Positivity

/-!
# An attained minimum at a prescribed distance

Move by the same amount along each of the N + 1 selected coordinates.
This cancels every linear coefficient in the maximization over the simplex.
-/

noncomputable section
namespace Inexact

variable {d N : ℕ}

theorem exists_minimizer (e : Fin (N + 1) ↪ Fin d) (a b t : ℕ → ℝ) (x₀ : E d)
    {D : ℝ} (hD : 0 < D) (ht : ∀ i, 0 ≤ t i)
    (hrel : ∀ i, b i = a i * (D / Real.sqrt (N + 1 : ℕ))) :
    ∃ xstar, value e a b t x₀ xstar = 0 ∧
      (∀ x, value e a b t x₀ xstar ≤ value e a b t x₀ x) ∧ ‖xstar - x₀‖ ≤ D := by
  let J := Finset.univ.map e
  let z := D / Real.sqrt (N + 1 : ℕ)
  let v : E d := WithLp.toLp 2 (fun j : Fin d => if j ∈ J then -z else 0)
  have hv (j : Fin d) : v j = if j ∈ J then -z else 0 := rfl
  have he (i : Fin (N + 1)) : v (e i) = -z := by
    have hi : e i ∈ J := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hv, ite_eq_left hi]
  have hvnorm : ‖v‖ ^ 2 = D ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ = ∑ j ∈ J, (v j) ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ?_).symm
        rw [hv, ite_eq_right hj, sq, zero_mul]
      _ = ∑ _j ∈ J, (-z) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hv, ite_eq_left hj]
      _ = ((N + 1 : ℕ) : ℝ) * z ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, neg_sq]
        simp only [J, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      _ = D ^ 2 := by
        have hm : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
        unfold z
        rw [div_pow, Real.sq_sqrt hm.le, mul_div_cancel₀ _ hm.ne']
  have hnonneg (x : E d) : 0 ≤ value e a b t x₀ x := by
    have h : phi e a b t x₀ x 0 ≤ value e a b t x₀ x :=
      phi_le_value (zero_mem_simplex N)
    simpa [phi] using h
  have hzero : value e a b t x₀ (x₀ + v) = 0 := by
    refine le_antisymm ?_ (hnonneg _)
    obtain ⟨u, _, hu⟩ := exists_maximizer e a b t x₀ (x₀ + v)
    rw [← hu]
    unfold phi
    refine Finset.sum_nonpos fun i _ => ?_
    have hbi : b i.val = a i.val * z := hrel i.val
    rw [add_sub_cancel_left, he, hbi, mul_neg, neg_add_cancel, zero_mul, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (div_nonneg (ht _) zero_le_two) (sq_nonneg _))
  refine ⟨x₀ + v, hzero, fun x => hzero.le.trans (hnonneg x), ?_⟩
  rw [add_sub_cancel_left]
  exact (sq_le_sq₀ (norm_nonneg v) hD.le).mp hvnorm.le

end Inexact

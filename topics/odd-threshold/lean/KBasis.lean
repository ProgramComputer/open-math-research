import KBase
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Ketcheson's translated basis for a single stability polynomial

Equations (4.5)–(4.7) of the dissertation use powers of `1 + X/r`.
First translate to the origin by Taylor expansion at `-r`. The weight of
the `j`th basis polynomial is the corresponding Taylor coefficient times
`r^j`. Translating back gives the falling factorials in the order equations.
-/

noncomputable section
namespace Threshold
open Polynomial Finset

private lemma derivative_value (ψ : ℝ[X]) (a : ℝ) (l : ℕ) :
    (derivative^[l] ψ).eval a = (l.factorial : ℝ) * (taylor a ψ).coeff l := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul, taylor_coeff]

private lemma taylor_nonneg {ψ : ℝ[X]} {a : ℝ}
    (hm : ∀ l : ℕ, 0 ≤ (derivative^[l] ψ).eval a) (l : ℕ) :
    0 ≤ (taylor a ψ).coeff l := by
  have h := hm l
  rw [derivative_value] at h
  exact nonneg_of_mul_nonneg_right h (Nat.cast_pos.mpr (Nat.factorial_pos l))

/-- For polynomials, testing all derivatives at the left endpoint suffices
on the entire interval to its right. This includes derivative order zero. -/
theorem derivatives_nonneg_of_left {ψ : ℝ[X]} {a x : ℝ}
    (hm : ∀ l : ℕ, 0 ≤ (derivative^[l] ψ).eval a) (hx : a ≤ x) :
    ∀ l : ℕ, 0 ≤ (derivative^[l] ψ).eval x := by
  intro l
  have ht (k : ℕ) : 0 ≤ (derivative^[k] (derivative^[l] ψ)).eval a := by
    rw [← Function.iterate_add_apply]
    exact hm _
  rw [← taylor_eval_sub a (derivative^[l] ψ) x, eval_eq_sum_range]
  exact sum_nonneg fun k _ => mul_nonneg (taylor_nonneg ht k) (pow_nonneg (sub_nonneg.mpr hx) k)

/-- If the derivative order exceeds the exponent, the product has a zero
factor. Otherwise every natural subtraction agrees with real subtraction. -/
private lemma falling_product (j l : ℕ) :
    (∏ t ∈ range l, ((j : ℝ) - t)) = (j.descFactorial l : ℝ) := by
  rcases le_or_gt l j with h | h
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun t ht => (Nat.cast_sub ((mem_range.mp ht).le.trans h)).symm
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero]
    exact prod_eq_zero (mem_range.mpr h) (sub_self _)

private def shifted {s : ℕ} (r : ℝ) (γ : Fin (s + 1) → ℝ) : ℝ[X] :=
  ∑ j, monomial j.val (γ j / r ^ j.val)

/-- Translate the sum of monomials back by `r` and extract the coefficient
of order `l`. The identity holds even for `l > s`. -/
private lemma basis_coeff {s : ℕ} {r : ℝ} (hr : 0 < r) (γ : Fin (s + 1) → ℝ) (l : ℕ) :
    (l.factorial : ℝ) * (taylor r (shifted r γ)).coeff l =
      ∑ j, γ j * ((∏ t ∈ range l, ((j.val : ℝ) - t)) / r ^ l) := by
  rw [taylor_coeff, shifted, map_sum, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hasseDeriv_monomial, eval_monomial, falling_product,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rcases le_or_gt l j.val with h | h
  · rw [pow_sub₀ r hr.ne' h]
    calc
      _ = (l.factorial : ℝ) * j.val.choose l *
          ((γ j / r ^ j.val) * r ^ j.val) * (r ^ l)⁻¹ := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]; ring
  · simp [Nat.choose_eq_zero_of_lt h]

/-- Extract nonnegative weights from the derivatives at `-r` and recover
the original coefficients as in equation (4.7). -/
theorem basis_forward {s : ℕ} {r : ℝ} {ψ : ℝ[X]} (hr : 0 < r) (hd : ψ.natDegree ≤ s)
    (hm : ∀ l : ℕ, 0 ≤ (derivative^[l] ψ).eval (-r)) :
    ∃ γ : Fin (s + 1) → ℝ, (∀ j, 0 ≤ γ j) ∧ ∀ l : ℕ,
      (l.factorial : ℝ) * ψ.coeff l =
        ∑ j, γ j * ((∏ t ∈ range l, ((j.val : ℝ) - t)) / r ^ l) := by
  let f := taylor (-r) ψ
  let γ : Fin (s + 1) → ℝ := fun j => f.coeff j.val * r ^ j.val
  have hd' : f.natDegree < s + 1 := by simpa [f] using Nat.lt_succ_of_le hd
  have hs : shifted r γ = f := by
    unfold shifted γ
    simp_rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]
    rw [Fin.sum_univ_eq_sum_range (fun j => monomial j (f.coeff j))]
    simpa only [C_mul_X_pow_eq_monomial] using (f.as_sum_range_C_mul_X_pow' hd').symm
  refine ⟨γ, fun j => mul_nonneg (taylor_nonneg hm j.val) (pow_nonneg hr.le j.val), ?_⟩
  intro l
  rw [← basis_coeff hr γ l, hs, show f = taylor (-r) ψ from rfl, taylor_taylor,
    add_neg_cancel, taylor_zero]

/-- Conversely, any nonnegative weights give a polynomial of degree at most
`s` with the prescribed coefficients and nonnegative derivatives at `-r`. -/
theorem basis_reverse {s : ℕ} {r : ℝ} {γ : Fin (s + 1) → ℝ} (hr : 0 < r)
    (hp : ∀ j, 0 ≤ γ j) :
    ∃ ψ : ℝ[X], ψ.natDegree ≤ s ∧ (∀ l : ℕ, 0 ≤ (derivative^[l] ψ).eval (-r)) ∧
      ∀ l : ℕ, (l.factorial : ℝ) * ψ.coeff l =
        ∑ j, γ j * ((∏ t ∈ range l, ((j.val : ℝ) - t)) / r ^ l) := by
  refine ⟨taylor r (shifted r γ), ?_, ?_, basis_coeff hr γ⟩
  · rw [natDegree_taylor, shifted]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)
  · intro l
    rw [derivative_value, taylor_taylor, neg_add_cancel, taylor_zero, shifted]
    apply mul_nonneg (Nat.cast_nonneg _)
    rw [← lcoeff_apply, map_sum]
    refine sum_nonneg fun j _ => ?_
    rw [lcoeff_apply, coeff_monomial, Finsupp.single_apply]
    split
    · exact div_nonneg (hp j) (pow_nonneg hr.le _)
    · exact le_rfl

end Threshold

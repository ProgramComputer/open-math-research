import Corner
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace Semaev
variable {K : Type*} [Field K]

private def monomialValue (X T c : K) : Bi K :=
  fun x t => X ^ x * T ^ t * c

private theorem timesA_monomialValue (X T c : K) :
    timesA (monomialValue X T c) = monomialValue X T ((X^2 + T^2) * c) := by
  funext x t
  simp only [timesA, monomialValue, pow_add]
  ring

private theorem timesB_monomialValue (X T c : K) :
    timesB (monomialValue X T c) = monomialValue X T ((X * T) * c) := by
  funext x t
  simp only [timesB, monomialValue, pow_succ]
  ring

private theorem timesC_monomialValue (a X T c : K) :
    timesC a (monomialValue X T c) = monomialValue X T ((X^2 * T^2 + a) * c) := by
  funext x t
  simp only [timesC, monomialValue, pow_add, smul_eq_mul]
  ring

private theorem timesPow_monomialValue (X T q : K) (op : Bi K → Bi K)
    (hop : ∀ c, op (monomialValue X T c) = monomialValue X T (q * c))
    (d : ℕ) (c : K) :
    timesPow op d (monomialValue X T c) = monomialValue X T (q^d * c) := by
  induction d generalizing c with
  | zero => simp [timesPow]
  | succ d ih => rw [timesPow, hop, ih, pow_succ, mul_assoc]

variable [CharP K 2]

private theorem binary_add_self (x : K) : x + x = 0 := by
  rw [← two_mul, show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_mul]

private theorem power_sum_recurrence (r s : K) (d : ℕ) :
    r^(d+1+1) + s^(d+1+1) =
      (r+s) * (r^(d+1) + s^(d+1)) + (r*s) * (r^d + s^d) := by
  have h : (r*s) * (r^d + s^d) + (r*s) * (r^d + s^d) = 0 := binary_add_self _
  calc
    _ = r^(d+1+1) + s^(d+1+1) +
        ((r*s) * (r^d + s^d) + (r*s) * (r^d + s^d)) := by rw [h, add_zero]
    _ = _ := by simp only [pow_succ]; ring

private theorem lucas_monomialValue (a X T r s : K)
    (hB : r+s = X*T) (hAC : r*s = (X^2+T^2) * (X^2*T^2+a))
    (d : ℕ) (c : K) :
    lucas a d (monomialValue X T c) = (r^d+s^d) * c := by
  induction d using Nat.twoStepInduction generalizing c with
  | zero => simp only [lucas, pow_zero, binary_add_self, zero_mul]
  | one => simp only [lucas, monomialValue, pow_one, hB]
  | more d ih ih' =>
    rw [lucas, timesB_monomialValue, timesC_monomialValue, timesA_monomialValue,
      ih', ih, power_sum_recurrence r s d, hB, hAC]
    ring

/-- The entry of the quadratic expansion tested at a monomial evaluation.
The two scaled roots `r` and `s` have sum `B = X*T` and product `A*C`. -/
private theorem quad_monomialValue (a X T r s : K)
    (hB : r+s = X*T) (hAC : r*s = (X^2+T^2) * (X^2*T^2+a))
    (D i j : ℕ) (c : K) :
    quad a D i j (monomialValue X T c) =
      if i ≤ j then
        if i = j then (X^2+T^2)^(D-j) * ((X^2*T^2+a)^i * c)
        else (r^(j-i)+s^(j-i)) * ((X^2+T^2)^(D-j) * ((X^2*T^2+a)^i * c))
      else 0 := by
  unfold quad
  split
  · dsimp only
    rw [timesPow_monomialValue X T _ _ (timesC_monomialValue a X T),
      timesPow_monomialValue X T _ _ (timesA_monomialValue X T)]
    split
    · simp [monomialValue]
    · exact lucas_monomialValue a X T r s hB hAC _ _
  · rfl

/-- Every entry of the binary quadratic expansion contributes the corresponding
monomial of the symmetric product. Above the diagonal, both orientations are
included. The root hypotheses are Vieta's identities for the quadratic. -/
theorem quad_eval (a X T y₁ y₂ : K)
    (hB : (X^2+T^2) * (y₁+y₂) = X*T)
    (hC : (X^2+T^2) * (y₁*y₂) = X^2*T^2+a)
    (D i j : ℕ) (hj : j ≤ D) (c : K) :
    quad a D i j (fun x t => X^x * T^t * c) =
      if i ≤ j then
        (X^2+T^2)^D * c * (y₁^i * y₂^j) +
          (if i < j then (X^2+T^2)^D * c * (y₁^j * y₂^i) else 0)
      else 0 := by
  let A := X^2+T^2
  have hsum : A*y₁ + A*y₂ = X*T := by rw [← mul_add]; exact hB
  have hprod : (A*y₁)*(A*y₂) = A*(X^2*T^2+a) := by
    calc
      _ = A*(A*(y₁*y₂)) := by ring
      _ = _ := by rw [hC]
  change quad a D i j (monomialValue X T c) = _
  rw [quad_monomialValue a X T (A*y₁) (A*y₂) hsum hprod]
  by_cases hij : i ≤ j
  · rw [if_pos hij, if_pos hij]
    rcases lt_or_eq_of_le hij with hlt | rfl
    · rw [if_neg hlt.ne, if_pos hlt, ← hC]
      change ((A*y₁)^(j-i)+(A*y₂)^(j-i)) * (A^(D-j) * ((A*(y₁*y₂))^i * c)) = _
      simp only [mul_pow]
      have hD : A^(j-i) * (A^(D-j)*A^i) = A^D := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have hy (y : K) : y^(j-i) * y^i = y^j := by rw [← pow_add, Nat.sub_add_cancel hij]
      calc
        _ = (A^(j-i) * (A^(D-j)*A^i)) * c * ((y₁^(j-i)*y₁^i) * y₂^i) +
            (A^(j-i) * (A^(D-j)*A^i)) * c * (y₁^i * (y₂^(j-i)*y₂^i)) := by ring
        _ = _ := by rw [hD, hy, hy, add_comm]
    · rw [if_pos rfl, if_neg (Nat.lt_irrefl _), add_zero, ← hC]
      change A^(D-i) * ((A*(y₁*y₂))^i * c) = A^D * c * (y₁^i*y₂^i)
      simp only [mul_pow]
      calc
        _ = (A^(D-i)*A^i) * c * (y₁^i*y₂^i) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj]
  · rw [if_neg hij, if_neg hij]

omit [CharP K 2] in
private theorem sum_ordered_pairs {I : Type*} [Fintype I] [LinearOrder I] (w : I → I → K) :
    (∑ i, ∑ j, if i ≤ j then w i j + (if i < j then w j i else 0) else 0) =
      ∑ i, ∑ j, w i j := by
  have split (i j : I) : (if i ≤ j then w i j + (if i < j then w j i else 0) else 0) =
      (if i ≤ j then w i j else 0) + (if i < j then w j i else 0) := by
    by_cases h : i ≤ j
    · simp [h]
    · have hlt : ¬ i < j := fun hlt => h hlt.le
      simp [h, hlt]
  simp_rw [split, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : I => if i < j then w j i else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ≤ j
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

/-- The expanded quadratic resultant gives the Poisson product
`A^D * f(y₁) * f(y₂)` for a coefficient vector of degree at most `D`.
Here `A = X²+T²` and the roots satisfy the two Vieta identities. -/
theorem quad_sum_eq_poisson_product (a X T y₁ y₂ : K)
    (hB : (X^2+T^2) * (y₁+y₂) = X*T)
    (hC : (X^2+T^2) * (y₁*y₂) = X^2*T^2+a)
    (D : ℕ) (c : Fin (D+1) → K) :
    (∑ i : Fin (D+1), ∑ j : Fin (D+1),
      quad a D i.val j.val (fun x t => X^x * T^t * (c i*c j))) =
      (X^2+T^2)^D * (∑ i, c i * y₁^i.val) * (∑ j, c j * y₂^j.val) := by
  let w (i j : Fin (D+1)) := (X^2+T^2)^D * (c i*c j) * (y₁^i.val * y₂^j.val)
  calc
    _ = ∑ i, ∑ j, if i ≤ j then w i j + (if i < j then w j i else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [quad_eval a X T y₁ y₂ hB hC D i.val j.val (by omega)]
      simp only [w, Fin.le_def, Fin.lt_def]
      by_cases hij : i.val ≤ j.val
      · by_cases hlt : i.val < j.val <;> simp [hij, hlt, mul_comm (c i) (c j)]
      · simp [hij]
    _ = ∑ i, ∑ j, w i j := sum_ordered_pairs w
    _ = _ := by
      rw [Finset.mul_sum (f := fun i : Fin (D+1) => c i * y₁^i.val), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [w]
      ring

end Semaev

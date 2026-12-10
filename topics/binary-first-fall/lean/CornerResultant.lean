import CornerPoisson
import FoldMap
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace Semaev
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If the test also kills the corner with zero target exponent, only the
corner with target exponent one contributes. -/
theorem fold_corner_of_top_zero (a : K) (m : ℕ) (hm : 1 ≤ m) (F : Test m V)
    (h : Discards (2^(m-1)) F) (htop : F (fun _ => 2^(m-1)) 0 = 0) :
    fold a m F = F (fun _ => 2^(m-1)-1) 1 := by
  rw [fold_corner a m hm F h, htop, zero_add]

/-- The corner with zero target exponent contributes for a test supported
on that single monomial. -/
theorem fold_top_corner_indicator (a : K) (m : ℕ) (hm : 1 ≤ m) :
    fold a m (fun e j => if j = 0 ∧ (∀ b, e b = 2^(m-1)) then (1 : K) else 0) = 1 := by
  rw [fold_corner a m hm]
  · simp
  · intro e j he _
    apply if_neg
    rintro ⟨_, h⟩
    obtain ⟨b, hb⟩ := he.2
    rw [h b] at hb
    omega

/-- The first recursive step expands the characteristic-two polynomial
`(X² + Z²)T² + XZT + X²Z² + a` against any test. -/
theorem fold_two (a : K) (F : Test 2 V) :
    fold a 2 F =
      (F (Fin.cons 2 (fun _ => 2)) 0 + F (Fin.cons 0 (fun _ => 2)) 2) +
        (F (Fin.cons 1 (fun _ => 1)) 1 +
          (F (Fin.cons 2 (fun _ => 0)) 2 + a • F (Fin.cons 0 (fun _ => 0)) 0)) := by
  simp [fold, pair, quad, timesPow, timesA, timesC, lucas, add_assoc]

private def coefficientTest {m : ℕ} (P : (Fin m → ℕ) → K) (k : ℕ) : Test m K :=
  fun e i => if i = k then P e else 0

private theorem fold_weighted (a : K) (m : ℕ) (P : (Fin m → ℕ) → K) (w : ℕ → K) :
    fold a m (fun e i => P e * w i) =
      ∑ k : Fin (2^(m-1)+1), fold a m (coefficientTest P k.val) * w k.val := by
  calc
    _ = fold a m (fun e i => ∑ k : Fin (2^(m-1)+1), w k.val • coefficientTest P k.val e i) := by
      apply fold_ext
      intro e i _ hi
      let k : Fin (2^(m-1)+1) := ⟨i, Nat.lt_succ_of_le hi⟩
      rw [Finset.sum_eq_single k]
      · simp [k, coefficientTest, smul_eq_mul, mul_comm]
      · intro b _ hb
        have hne : i ≠ b.val := fun h => hb (Fin.ext h.symm)
        simp [coefficientTest, hne]
      · simp
    _ = _ := by
      rw [fold_finset_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [fold_smul, smul_eq_mul, mul_comm]

private theorem quad_eval_mul (a : K) (D i j : ℕ) (U T c : K) :
    quad a D i j (fun x t => U^x * T^t * c) =
      c * quad a D i j (fun x t => U^x * T^t) := by
  let L : K →ₗ[K] K := c • LinearMap.id
  change _ = L (quad a D i j (fun x t => U^x * T^t))
  rw [map_quad]
  congr 1
  funext x t
  change _ = c * (U^x * T^t)
  exact mul_comm _ _

/-- One recursive Semaev evaluation is the Poisson product of the two previous
Semaev evaluations at the roots of the last quadratic. The Vieta identities
for those roots are expressed without dividing by the quadratic coefficient. -/
theorem fold_eq_poisson_product [CharP K 2] (a U T y₁ y₂ : K)
    (hB : (U^2+T^2) * (y₁+y₂) = U*T)
    (hC : (U^2+T^2) * (y₁*y₂) = U^2*T^2+a)
    (m : ℕ) (hm : 1 ≤ m) (X : Fin m → K) :
    fold a (m+1) (fun e i => (∏ b, (Fin.cons U X) b ^ e b) * T^i) =
      (U^2+T^2)^(2^(m-1)) *
        fold a m (fun e i => (∏ b, X b ^ e b) * y₁^i) *
        fold a m (fun e i => (∏ b, X b ^ e b) * y₂^i) := by
  cases m with
  | zero => omega
  | succ m =>
    let D : ℕ := 2^m
    let P (e : Fin (m+1) → ℕ) : K := ∏ b, X b ^ e b
    let F : Test (m+1+1) K := fun e i => (∏ b, (Fin.cons U X) b ^ e b) * T^i
    let Q (i j : ℕ) : K := quad a D i j (fun x t => U^x*T^t)
    let c (i : ℕ) : K := fold a (m+1) (coefficientTest P i)
    have hpair (e f : Fin (m+1) → ℕ) (i j : ℕ) :
        pair a D F e i f j = (P e*P f) * Q i j := by
      unfold pair Q
      rw [← quad_eval_mul]
      congr 1
      funext x t
      simp only [F, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_add,
        Finset.prod_mul_distrib, P]
      ring
    have hinner (e : Fin (m+1) → ℕ) (i : ℕ) :
        fold a (m+1) (pair a D F e i) =
          ∑ j : Fin (D+1), c j.val * (P e*Q i j.val) := by
      change fold a (m+1) (pair a D F e i) =
        ∑ j : Fin (2^((m+1)-1)+1), fold a (m+1) (coefficientTest P j.val) * (P e*Q i j.val)
      rw [← fold_weighted a (m+1) P (fun j => P e * Q i j)]
      congr 1
      funext f j
      rw [hpair]
      ring
    have houter (j : ℕ) :
        fold a (m+1) (fun e i => c j * (P e*Q i j)) =
          ∑ i : Fin (D+1), c i.val * (c j * Q i.val j) := by
      change fold a (m+1) _ =
        ∑ i : Fin (2^((m+1)-1)+1), fold a (m+1) (coefficientTest P i.val) * (c j*Q i.val j)
      rw [← fold_weighted a (m+1) P (fun i => c j * Q i j)]
      congr 1
      funext e i
      ring
    change fold a (m+1) (fun e i => fold a (m+1) (pair a D F e i)) =
      (U^2+T^2)^D * fold a (m+1) (fun e i => P e * y₁^i) *
        fold a (m+1) (fun e i => P e * y₂^i)
    rw [fold_weighted a (m+1) P (fun i => y₁^i), fold_weighted a (m+1) P (fun i => y₂^i)]
    calc
      _ = fold a (m+1) (fun e i => ∑ j : Fin (D+1), c j.val * (P e * Q i j.val)) := by
        congr 1
        funext e i
        exact hinner e i
      _ = ∑ j : Fin (D+1), ∑ i : Fin (D+1), c i.val * (c j.val * Q i.val j.val) := by
        rw [fold_finset_sum]
        exact Finset.sum_congr rfl (fun j _ => houter j.val)
      _ = ∑ i : Fin (D+1), ∑ j : Fin (D+1),
          quad a D i.val j.val (fun x t => U^x * T^t * (c i.val*c j.val)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [quad_eval_mul, ← mul_assoc]
      _ = _ := quad_sum_eq_poisson_product a U T y₁ y₂ hB hC D (fun i => c i.val)

end Semaev

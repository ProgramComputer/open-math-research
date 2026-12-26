import LQuestion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinate identities in every finite Euclidean dimension. -/

namespace Composition

variable {n : ℕ}

lemma dc (x y : V n) : dot x y = dot y x :=
  Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

lemma da (x y z : V n) : dot (x+y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma ad (x y z : V n) : dot x (y+z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma ds (x y z : V n) : dot (x-y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma sd (x y z : V n) : dot x (y-z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dm (a : ℝ) (x y : V n) : dot (a • x) y = a * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma md (a : ℝ) (x y : V n) : dot x (a • y) = a * dot x y := by
  rw [dc, dm, dc y]

lemma dz (x : V n) : dot (0 : V n) x = 0 := by simp [dot]

lemma zd (x : V n) : dot x (0 : V n) = 0 := by rw [dc, dz]

lemma snn (x : V n) : 0 ≤ sq x :=
  Finset.sum_nonneg (s := Finset.univ) (f := fun i => x i * x i) fun i _ => mul_self_nonneg (x i)

lemma sz {x : V n} (h : sq x ≤ 0) : x = 0 := by
  funext i
  have hi : x i * x i ≤ sq x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (by rw [pow_two]; exact le_antisymm (hi.trans h) (mul_self_nonneg _))

lemma dot_bound (x y : V n) (h : sq x ≤ sq y) : dot x y ≤ sq y := by
  have d := snn (x-y)
  simp only [sq, ds, sd, dc y x] at d h ⊢
  linarith

end Composition

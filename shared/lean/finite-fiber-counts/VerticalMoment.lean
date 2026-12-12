import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace VerticalMoment

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-- The number of pairs above the selected abscissae at shift b. -/
def pointCount (S : Finset ι) (f : ι → ZMod p) (b : ZMod p) : ℕ :=
  ((S ×ˢ Finset.univ).filter (fun w => w.2 ^ 2 = f w.1 + b)).card

def collisionCount (S : Finset ι) (f : ι → ZMod p) : ℕ :=
  ((S ×ˢ S).filter (fun w => f w.1 = f w.2)).card

theorem pointCount_centered (hp : ringChar (ZMod p) ≠ 2)
    (S : Finset ι) (f : ι → ZMod p) (b : ZMod p) :
    (pointCount S f b : ℤ) - (S.card : ℤ) =
      ∑ x ∈ S, quadraticChar (ZMod p) (f x + b) := by
  unfold pointCount
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  have hfiber (x : ι) :
      (∑ y : ZMod p, if y ^ 2 = f x + b then (1 : ℤ) else 0) =
        quadraticChar (ZMod p) (f x + b) + 1 := by
    rw [← Finset.sum_filter]
    simpa using quadraticChar_card_sqrts hp (f x + b)
  simp_rw [hfiber, Finset.sum_add_distrib]
  simp

theorem second_moment (hp : ringChar (ZMod p) ≠ 2)
    (autocorrelation : ∀ u v : ZMod p,
      (∑ b : ZMod p, quadraticChar (ZMod p) (u + b) * quadraticChar (ZMod p) (v + b)) =
        if u = v then (p : ℤ) - 1 else -1)
    (S : Finset ι) (f : ι → ZMod p) :
    (∑ b : ZMod p, ((pointCount S f b : ℤ) - (S.card : ℤ)) ^ 2) =
      (p : ℤ) * (collisionCount S f : ℤ) - (S.card : ℤ) ^ 2 := by
  have expand (b : ZMod p) :
      (∑ x ∈ S, quadraticChar (ZMod p) (f x + b)) ^ 2 =
        ∑ w ∈ S ×ˢ S, quadraticChar (ZMod p) (f w.1 + b) *
          quadraticChar (ZMod p) (f w.2 + b) := by
    rw [pow_two, Finset.sum_mul, Finset.sum_product]
    simp_rw [Finset.mul_sum]
  simp_rw [pointCount_centered hp, expand]
  rw [Finset.sum_comm]
  simp_rw [autocorrelation]
  have hterm (w : ι × ι) :
      (if f w.1 = f w.2 then (p : ℤ) - 1 else -1) =
        (p : ℤ) * (if f w.1 = f w.2 then 1 else 0) - 1 := by
    split <;> simp_all
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  simp [collisionCount, Finset.card_product, pow_two]

theorem second_moment_nonzero (hp : ringChar (ZMod p) ≠ 2)
    (autocorrelation : ∀ u v : ZMod p,
      (∑ b : ZMod p, quadraticChar (ZMod p) (u + b) * quadraticChar (ZMod p) (v + b)) =
        if u = v then (p : ℤ) - 1 else -1)
    (S : Finset ι) (f : ι → ZMod p) :
    (∑ b ∈ Finset.univ.erase 0, ((pointCount S f b : ℤ) - (S.card : ℤ)) ^ 2) =
      (p : ℤ) * (collisionCount S f : ℤ) - (S.card : ℤ) ^ 2 -
      ((pointCount S f 0 : ℤ) - (S.card : ℤ)) ^ 2 := by
  rw [← second_moment hp autocorrelation]
  rw [← Finset.sum_erase_add Finset.univ
    (fun b => ((pointCount S f b : ℤ) - (S.card : ℤ)) ^ 2)
    (Finset.mem_univ 0)]
  ring

end VerticalMoment

#print axioms VerticalMoment.pointCount_centered
#print axioms VerticalMoment.second_moment
#print axioms VerticalMoment.second_moment_nonzero

import RepositoryColorCombinatorial
import WeightedCycleCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.ColorAnchor
open Finset
open scoped Classical
noncomputable section

/-- The weight of a color is the number of labels assigned that color. -/
def wordFiberWeight {n p : ℕ} (w : Fin n → Fin p) (c : Fin p) : ℕ :=
  ((univ : Finset (Fin n)).filter fun x => w x = c).card

theorem wordFiberWeight_sum {n p : ℕ} (w : Fin n → Fin p) (s : Finset (Fin p)) :
    ∑ c ∈ s, wordFiberWeight w c =
      ((univ : Finset (Fin n)).filter fun x => w x ∈ s).card :=
  sum_card_fiberwise_eq_card_filter _ _ w

theorem wordFiberWeight_total {n p : ℕ} (w : Fin n → Fin p) :
    (∑ c : Fin p, (wordFiberWeight w c : ℝ)) = n := by
  exact_mod_cast (show ∑ c : Fin p, wordFiberWeight w c = n by
    rw [wordFiberWeight_sum]
    simp)

theorem wordFiberWeight_orbit {n p : ℕ} (w : Fin n → Fin p)
    (π : Equiv.Perm (Fin p)) (c : Fin p) {d : DecidablePred (π.SameCycle c)} :
    (∑ b ∈ @Finset.filter (Fin p) (π.SameCycle c) d univ, (wordFiberWeight w b : ℝ)) = load w π c := by
  classical
  rw [filter_congr_decidable univ (π.SameCycle c) d]
  exact_mod_cast (show ∑ d ∈ univ.filter (π.SameCycle c), wordFiberWeight w d = load w π c by
    rw [wordFiberWeight_sum]
    let s := (univ : Finset (Fin n)).filter fun x => w x ∈ univ.filter (π.SameCycle c)
    let e : (↑s : Type) ≃ {x : Fin n // π.SameCycle c (w x)} :=
      Equiv.subtypeEquiv (Equiv.refl _) fun _ => by simp [s]
    change s.card = load w π c
    rw [← Fintype.card_coe s, load, ← Nat.card_congr e, Nat.card_eq_fintype_card])

/-- Counting accepted pairs is a sum over fixed words. -/
theorem accepted_card_sum_words (n p k : ℕ) :
    Nat.card (Accepted n p k) =
      ∑ w : Fin n → Fin p,
        Nat.card {π : Equiv.Perm (Fin p) // ∀ c, k ≤ load w π c} := by
  classical
  let e : Accepted n p k ≃
      (Σ w : Fin n → Fin p, {π : Equiv.Perm (Fin p) // ∀ c, k ≤ load w π c}) :=
    { toFun := fun x => ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
      invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]

/-- Weighted acceptance for the fiber counts is exactly acceptance of the same
word and color permutation under the original orbit-load test. -/
theorem weighted_count_word_fibers {n p : ℕ} (k : ℕ) (w : Fin n → Fin p) :
    OpenMathResearch.WeightedCycles.count (fun c => (wordFiberWeight w c : ℝ)) k
      (univ : Finset (Fin p)) =
    Nat.card {π : Equiv.Perm (Fin p) // ∀ c, k ≤ load w π c} := by
  classical
  rw [OpenMathResearch.WeightedCycles.count_univ]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) fun π => ?_
  rw [OpenMathResearch.WeightedCycles.acceptable_iff]
  simp only [Equiv.refl_apply, wordFiberWeight_orbit]
  constructor <;> intro h c <;> exact_mod_cast h c

end
#print axioms accepted_card_sum_words
#print axioms weighted_count_word_fibers
end OpenMathResearch.LongCycleExcedances.ColorAnchor

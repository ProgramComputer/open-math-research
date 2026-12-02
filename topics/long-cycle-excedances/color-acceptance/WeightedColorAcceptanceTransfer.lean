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
end OpenMathResearch.LongCycleExcedances.ColorAnchor

namespace RepositoryQuotientAudit
open Finset LongCycles OpenMathResearch.LongCycleExcedances

/-- A fixed-word acceptance bound averages to a bound for the actual normalized
coefficient. The comparison uses the nonnegative binomial-transform error. -/
theorem original_normalized_coefficient_bound_of_word_counts {n p k : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ k)
    (hbound : ∀ w : Fin n → Fin p,
      (k:ℝ) * (Nat.card {π : Equiv.Perm (Fin p) // ∀ c, k ≤ ColorAnchor.load w π c} : ℝ) ≤
        ((p-1).factorial:ℝ)*n) :
    (k:ℝ)*p*((enumerator n k).coeff p/(p:ℝ)^n) ≤ n := by
  classical
  let C (w : Fin n → Fin p) :=
    Nat.card {π : Equiv.Perm (Fin p) // ∀ c, k ≤ ColorAnchor.load w π c}
  have hcard : ColorAnchor.taggedCount n p k = ∑ w : Fin n → Fin p, C w :=
    ColorAnchor.accepted_card_sum_words n p k
  have hsum : (k:ℝ)*ColorAnchor.taggedCount n p k ≤
      (p:ℝ)^n * (((p-1).factorial:ℝ)*n) := by
    rw [hcard, Nat.cast_sum, mul_sum]
    calc
      _ ≤ ∑ _w : Fin n → Fin p, ((p-1).factorial:ℝ)*n :=
        sum_le_sum fun w _ => hbound w
      _ = _ := by simp [nsmul_eq_mul]
  have hf : (p.factorial:ℝ) = p*((p-1).factorial:ℝ) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simp [Nat.factorial_succ, mul_comm]
  have hpR : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hPow : (0:ℝ) < (p:ℝ)^n := pow_pos hpR _
  have hF : (0:ℝ) < p.factorial := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hCount : (k:ℝ)*p*(ColorAnchor.realCount n p k/(p:ℝ)^n) ≤ n := by
    unfold ColorAnchor.realCount ColorAnchor.normalizedCount
    push_cast
    rw [div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hF hPow)).mpr
    calc
      _ = (p:ℝ)*((k:ℝ)*ColorAnchor.taggedCount n p k) := by ring
      _ ≤ (p:ℝ)*((p:ℝ)^n*((p-1).factorial*n)) :=
        mul_le_mul_of_nonneg_left hsum hpR.le
      _ = _ := by rw [hf]; ring
  have herror := (original_color_acceptance_error hn hp hk).1
  rw [sub_div, sub_nonneg] at herror
  exact (mul_le_mul_of_nonneg_left herror (by positivity)).trans hCount

/-- Apply a deterministic weighted-cycle count estimate to each original
color word, then average over the words. -/
theorem original_normalized_coefficient_bound_of_weighted_cycles {n p k : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hk : 2 ≤ k)
    (hweighted : ∀ (w : Fin p → ℝ) (s : Finset (Fin p)), s.Nonempty →
      (∀ c ∈ s, 0 ≤ w c) →
      (k:ℝ)*(OpenMathResearch.WeightedCycles.count w k s:ℝ) ≤
        ((s.card-1).factorial:ℝ)*(∑ c ∈ s, w c)) :
    (k:ℝ)*p*((enumerator n k).coeff p/(p:ℝ)^n) ≤ n := by
  classical
  apply original_normalized_coefficient_bound_of_word_counts hn hp hk
  intro w
  let weight : Fin p → ℝ := fun c => ColorAnchor.wordFiberWeight w c
  have hs : (univ : Finset (Fin p)).Nonempty := ⟨⟨0,hp⟩,mem_univ _⟩
  have h := hweighted weight univ hs (fun c _ => Nat.cast_nonneg _)
  rw [show weight = (fun c => (ColorAnchor.wordFiberWeight w c : ℝ)) from rfl,
    ColorAnchor.weighted_count_word_fibers,card_univ,Fintype.card_fin] at h
  exact h.trans_eq (congrArg (((p-1).factorial:ℝ) * ·) (ColorAnchor.wordFiberWeight_total w))

#print axioms original_normalized_coefficient_bound_of_word_counts
#print axioms original_normalized_coefficient_bound_of_weighted_cycles
end RepositoryQuotientAudit

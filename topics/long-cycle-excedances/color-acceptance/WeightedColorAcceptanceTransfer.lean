import WeightedColorWordFibers

set_option autoImplicit false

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

import WeightedColorAcceptanceTransfer
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace RepositoryQuotientAudit
open Finset LongCycles OpenMathResearch.LongCycleExcedances OpenMathResearch.WeightedCycles
open scoped Classical

private theorem clipped_ge_power (b k : ℕ) (hk : 0 < k) :
    (k:ℝ)*(1-(1-1/(k:ℝ))^b) ≤ min (b:ℝ) (k:ℝ) := by
  have hkR : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have kOne : (1:ℝ) ≤ k := by exact_mod_cast hk
  let q : ℝ := 1-1/(k:ℝ)
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hkR).mpr kOne)
  have hq1 : q ≤ 1 := by exact sub_le_self _ (by positivity)
  change (k:ℝ)*(1-q^b) ≤ min (b:ℝ) (k:ℝ)
  apply le_min
  · induction b with
    | zero => simp
    | succ b ih =>
      push_cast
      have hqpow : q^b ≤ 1 := pow_le_one₀ hq hq1
      have hsplit : (k:ℝ)*(1-q^(b+1)) = (k:ℝ)*(1-q^b)+q^b := by
        rw [pow_succ]
        dsimp only [q]
        field_simp
        ring
      rw [hsplit]
      linarith
  · have hqp : 0 ≤ q^b := pow_nonneg hq _
    nlinarith

private theorem word_clipped_total {n p k : ℕ} (w : Fin n → Fin p) (hn : k ≤ n) :
    (k:ℝ) ≤ ∑ c : Fin p, min (ColorAnchor.wordFiberWeight w c : ℝ) (k:ℝ) := by
  by_cases h : ∃ c, k ≤ ColorAnchor.wordFiberWeight w c
  · obtain ⟨c,hc⟩ := h
    have hmin : min (ColorAnchor.wordFiberWeight w c : ℝ) (k:ℝ) = (k:ℝ) :=
      min_eq_right (by exact_mod_cast hc)
    calc
      (k:ℝ) = min (ColorAnchor.wordFiberWeight w c : ℝ) (k:ℝ) := hmin.symm
      _ ≤ _ := single_le_sum (fun c _ => le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mem_univ c)
  · push Not at h
    have he : (∑ c : Fin p, min (ColorAnchor.wordFiberWeight w c : ℝ) (k:ℝ)) = n := by
      calc
        _ = ∑ c : Fin p, (ColorAnchor.wordFiberWeight w c : ℝ) := by
          apply sum_congr rfl
          intro c _
          exact min_eq_left (by exact_mod_cast (h c).le)
        _ = _ := ColorAnchor.wordFiberWeight_total w
    rw [he]
    exact_mod_cast hn

private theorem sum_word_fiber_powers {n p : ℕ} (c : Fin p) (q : ℝ) :
    (∑ w : Fin n → Fin p, q^(ColorAnchor.wordFiberWeight w c)) = ((p:ℝ)-1+q)^n := by
  have factor (w : Fin n → Fin p) :
      (∏ x : Fin n, if w x = c then q else 1) = q^(ColorAnchor.wordFiberWeight w c) := by
    rw [Finset.prod_ite]
    simp [ColorAnchor.wordFiberWeight]
  have one_letter : (∑ a : Fin p, if a = c then q else 1) = (p:ℝ)-1+q := by
    have he (a : Fin p) : (if a = c then q else 1) = 1 - (if a = c then 1-q else 0) := by
      split <;> simp_all
    simp_rw [he]
    simp
    ring
  calc
    _ = ∑ w : Fin n → Fin p, ∏ x : Fin n, if w x = c then q else 1 := by
      simp_rw [factor]
    _ = ∏ _x : Fin n, ∑ a : Fin p, if a = c then q else 1 :=
      (Fintype.prod_sum (fun (_ : Fin n) (a : Fin p) => if a = c then q else 1)).symm
    _ = _ := by simp only [one_letter, prod_const, card_univ, Fintype.card_fin]

private theorem clipped_word_sum {n p k : ℕ} (hk : 0 < k) (hp : 0 < p) :
    (p:ℝ)^n*p*k*(1-(1-1/((k:ℝ)*p))^n) ≤
      ∑ w : Fin n → Fin p, ∑ c : Fin p, min (ColorAnchor.wordFiberWeight w c : ℝ) (k:ℝ) := by
  have hpR : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hkR : (0:ℝ) < k := Nat.cast_pos.mpr hk
  let q : ℝ := 1-1/(k:ℝ)
  let t : ℝ := 1-1/((k:ℝ)*p)
  have ht : (p:ℝ)*t = (p:ℝ)-1+q := by
    dsimp only [q,t]
    field_simp
    ring
  have hsingle (c : Fin p) :
      (p:ℝ)^n*k*(1-t^n) ≤ ∑ w : Fin n → Fin p, min (ColorAnchor.wordFiberWeight w c : ℝ) (k:ℝ) := by
    calc
      _ = (k:ℝ)*((p:ℝ)^n-(((p:ℝ)-1+q)^n)) := by rw [← ht,mul_pow]; ring
      _ = ∑ w : Fin n → Fin p, (k:ℝ)*(1-q^(ColorAnchor.wordFiberWeight w c)) := by
        rw [← sum_word_fiber_powers c q,mul_sub,← mul_sum]
        simp [mul_sub,sum_sub_distrib,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun w _ => clipped_ge_power (ColorAnchor.wordFiberWeight w c) k hk
  calc
    _ = ∑ _c : Fin p, (p:ℝ)^n*k*(1-t^n) := by simp [nsmul_eq_mul]; ring
    _ ≤ ∑ c : Fin p, ∑ w : Fin n → Fin p, min (ColorAnchor.wordFiberWeight w c : ℝ) (k:ℝ) :=
      sum_le_sum fun c _ => hsingle c
    _ = _ := sum_comm

/-- Average a clipped deterministic count bound over the original words to
obtain a lower bound on the original color acceptance density. -/
theorem original_color_density_lower_of_weighted_cycles {n p k : ℕ}
    (hn : k ≤ n) (hp : 0 < p) (hk : 2 ≤ k)
    (hweighted : ∀ (w : Fin p → ℝ) (s : Finset (Fin p)), s.Nonempty →
      (∀ c ∈ s, 0 ≤ w c) →
      (k:ℝ) ≤ (∑ c ∈ s, min (w c) (k:ℝ)) →
      ((s.card-1).factorial:ℝ)*(∑ c ∈ s, min (w c) (k:ℝ)) ≤
        3*(k:ℝ)*(count w k s:ℝ)) :
    (1-(1-1/((k:ℝ)*p))^n)/3 ≤ ColorAnchor.realCount n p k/(p:ℝ)^n := by
  classical
  have hs : (univ : Finset (Fin p)).Nonempty := ⟨⟨0,hp⟩,mem_univ _⟩
  have hf : (p.factorial:ℝ) = p*((p-1).factorial:ℝ) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simp [Nat.factorial_succ,mul_comm]
  let t : ℝ := 1-1/((k:ℝ)*p)
  have hF' : (0:ℝ) < (p-1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hF : (0:ℝ) < p.factorial := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hPow : (0:ℝ) < (p:ℝ)^n := pow_pos (Nat.cast_pos.mpr hp) _
  have hK : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsum :
      ((p-1).factorial:ℝ) *
        (∑ w : Fin n → Fin p, ∑ c : Fin p, min (ColorAnchor.wordFiberWeight w c : ℝ) (k:ℝ)) ≤
      3*(k:ℝ)*ColorAnchor.taggedCount n p k := by
    have hcard : ColorAnchor.taggedCount n p k =
        ∑ w : Fin n → Fin p, Nat.card {π : Equiv.Perm (Fin p) // ∀ c, k ≤ ColorAnchor.load w π c} :=
      ColorAnchor.accepted_card_sum_words n p k
    rw [hcard,Nat.cast_sum,mul_sum,mul_sum]
    apply sum_le_sum
    intro w _
    have h := hweighted (fun c => (ColorAnchor.wordFiberWeight w c : ℝ)) univ hs
      (fun _ _ => Nat.cast_nonneg _) (word_clipped_total w hn)
    rw [card_univ,Fintype.card_fin,ColorAnchor.weighted_count_word_fibers] at h
    exact h
  have hcombine := (mul_le_mul_of_nonneg_left (clipped_word_sum (by omega : 0 < k) hp (n := n))
    hF'.le).trans hsum
  unfold ColorAnchor.realCount ColorAnchor.normalizedCount
  push_cast
  rw [div_div]
  apply (div_le_div_iff₀ (by norm_num) (mul_pos hF hPow)).mpr
  apply le_of_mul_le_mul_left _ hK
  calc
    _ = ((p-1).factorial:ℝ)*((p:ℝ)^n*p*k*(1-t^n)) := by rw [hf]; ring
    _ ≤ _ := hcombine.trans_eq (by ring)

/-- The error for the exact original normalized coefficient is the same
binomial-transform error as in the acceptance comparison. -/
theorem original_normalized_coefficient_lower_of_weighted_cycles {n p k : ℕ}
    (hn : k ≤ n) (hp : 0 < p) (hk : 2 ≤ k)
    (hweighted : ∀ (w : Fin p → ℝ) (s : Finset (Fin p)), s.Nonempty →
      (∀ c ∈ s, 0 ≤ w c) →
      (k:ℝ) ≤ (∑ c ∈ s, min (w c) (k:ℝ)) →
      ((s.card-1).factorial:ℝ)*(∑ c ∈ s, min (w c) (k:ℝ)) ≤
        3*(k:ℝ)*(count w k s:ℝ)) :
    (1-(1-1/((k:ℝ)*p))^n)/3 - 2*((n:ℝ)*(1-1/(p:ℝ))^n) ≤
      (enumerator n k).coeff p/(p:ℝ)^n := by
  have hlo := original_color_density_lower_of_weighted_cycles hn hp hk hweighted
  have he := (original_color_acceptance_error (by omega : 0 < n) hp hk).2
  rw [sub_div] at he
  linarith only [hlo,he]

#print axioms original_color_density_lower_of_weighted_cycles
#print axioms original_normalized_coefficient_lower_of_weighted_cycles
end RepositoryQuotientAudit

import Users
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

/-! A symmetric function on the Boolean cube is determined by its averages
over independent bits. The substitution `t = q / (1 + q)` assigns the
weight `q ^ k` to each point with `k` true bits after rescaling. Comparing
the sums at `q` and `2 * q` then eliminates one level at a time. -/
noncomputable section
namespace Congestion
open Finset

variable {I : Type} [Fintype I]

-- Match true coordinates and false coordinates separately.
private lemma perm_of_count_eq (a b : I → Bool) (h : count a = count b) :
    ∃ σ : Equiv.Perm I, (fun i => b (σ i)) = a := by
  have ht : Fintype.card {i // a i = true} = Fintype.card {i // b i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h
  let e := Fintype.equivOfCardEq ht
  let d := Fintype.equivOfCardEq
    (Fintype.card_compl_eq_card_compl (fun i => a i = true) (fun i => b i = true) ht)
  refine ⟨Equiv.subtypeCongr e d, ?_⟩
  funext i
  rw [Equiv.subtypeCongr, Equiv.trans_apply, Bool.eq_iff_iff]
  by_cases hi : a i = true
  · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun j => a j = true) hi]
    exact iff_of_true (e ⟨i, hi⟩).property hi
  · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun j => a j = true) hi]
    exact iff_of_false (d ⟨i, hi⟩).property hi

-- Clearing one denominator per coordinate leaves q for each true bit.
private lemma scaled_weight (a : I → Bool) (q : ℝ) (hq : 1 + q ≠ 0) :
    (∏ _ : I, (1 + q)) * (∏ i, prob (q / (1 + q)) (a i)) = q ^ count a := by
  have cancel : (1 + q) * (q / (1 + q)) = q := mul_div_cancel₀ q hq
  calc
    _ = ∏ i, (if a i then q else 1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      unfold prob
      split
      · exact cancel
      · rw [mul_sub, mul_one, cancel, add_sub_cancel_right]
    _ = q ^ count a := by
      rw [← Finset.prod_filter (fun i => a i = true) (fun _ => q), Finset.prod_const, count]

-- Erasing a point from another level preserves the target value up to
-- a nonzero factor. Once only the target level remains, take q = 1.
private lemma isolate_level (b : I → Bool) (s : Finset (I → Bool)) :
    b ∈ s → ∀ f : (I → Bool) → ℝ,
    (∀ a, count b = count a → f a = f b) →
    (∀ q : ℝ, 0 < q → ∑ a ∈ s, f a * q ^ count a = 0) → f b = 0 := by
  classical
  induction s using Finset.eraseInduction with | _ s ih
  intro hb f hf h
  by_cases diff : ∃ a ∈ s, count b ≠ count a
  · obtain ⟨a, ha, hd⟩ := diff
    let g := fun u : I → Bool => f u * ((2 : ℝ) ^ count u - 2 ^ count a)
    have hb' : b ∈ s.erase a := mem_erase.mpr ⟨fun e => hd (congrArg count e), hb⟩
    have z : g b = 0 := by
      apply ih a ha hb' g
      · intro u hu
        unfold g
        rw [hf u hu, hu]
      · intro q hq
        rw [Finset.sum_erase s (f := fun u => g u * q ^ count u) (a := a) (by simp [g])]
        calc
          _ = (∑ u ∈ s, f u * (2 * q) ^ count u) -
              2 ^ count a * (∑ u ∈ s, f u * q ^ count u) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro u _
            unfold g
            rw [mul_pow]
            ring
          _ = 0 := by rw [h _ (mul_pos zero_lt_two hq), h q hq, mul_zero, sub_zero]
    change f b * ((2 : ℝ) ^ count b - 2 ^ count a) = 0 at z
    have nz : (2 : ℝ) ^ count b - 2 ^ count a ≠ 0 :=
      sub_ne_zero.mpr fun e => hd ((pow_right_strictMono₀ (one_lt_two : (1 : ℝ) < 2)).injective e)
    exact (mul_eq_zero.mp z).resolve_right nz
  · have c (a : I → Bool) (ha : a ∈ s) : f a = f b := by
      apply hf
      by_contra hne
      exact diff ⟨a, ha, hne⟩
    have z := h 1 one_pos
    simp only [one_pow, mul_one] at z
    rw [Finset.sum_eq_card_nsmul c, nsmul_eq_mul] at z
    have hs : s.Nonempty := ⟨b, hb⟩
    have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'
    exact (mul_eq_zero.mp z).resolve_left hn

variable [DecidableEq I]

/-- Symmetry makes every level sum a positive integer multiple of any
one value on that level. -/
lemma symmetric_zero (f : (I → Bool) → ℝ)
    (same : ∀ (b : I → Bool) (σ : Equiv.Perm I), f (fun k => b (σ k)) = f b)
    (zero : ∀ t : ℝ, avg t f = 0) (b : I → Bool) : f b = 0 := by
  apply isolate_level b univ (mem_univ _) f
  · intro a ha
    obtain ⟨σ, hσ⟩ := perm_of_count_eq b a ha
    rw [← same a σ, hσ]
  · intro q hq
    have hd : 1 + q ≠ 0 := (add_pos one_pos hq).ne'
    calc
      _ = (∏ _ : I, (1 + q)) * avg (q / (1 + q)) f := by
        rw [avg, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [← mul_assoc, scaled_weight a q hd, mul_comm]
      _ = 0 := by rw [zero, mul_zero]

end Congestion

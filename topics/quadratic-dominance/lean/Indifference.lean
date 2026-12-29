import Tests

/-! Recover individual indifference from zero aggregate deviation at each
pure profile, using symmetry and the irrelevance of a player's own bit. -/
noncomputable section
namespace Congestion
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

lemma each_zero (f : I → (I → Bool) → ℝ)
    (equiv : ∀ (b : I → Bool) (π : Equiv.Perm I) (i : I), f i (fun j => b (π j)) = f (π i) b)
    (ignore : ∀ i b c, (∀ j, j ≠ i → b j = c j) → f i b = f i c)
    (zero : ∀ b, ∑ i, f i b = 0) (b : I → Bool) (i : I) :
    f i b = 0 := by
  induction h : count b using Nat.strong_induction_on generalizing b i with
  | _ n ih =>
    have on : ∀ j, b j = true → f j b = 0 := by
      intro j hj
      let c := fun k => if k = j then false else b k
      have diff : count c < n := by
        rw [← h]
        apply card_lt_card
        refine ⟨?_,fun he => ?_⟩
        · intro k hk
          have hc := (mem_filter.mp hk).2
          have ne : k ≠ j := by rintro rfl; simp [c] at hc
          simpa [c,ne] using hk
        · have := he (show j ∈ univ.filter (fun k => b k = true) by simp [hj])
          simp [c] at this
      rw [ignore j b c (by intro k hk; simp [c,hk])]
      exact ih (count c) diff c j rfl
    by_cases hi : b i = true
    · exact on i hi
    have same : ∀ j, b j ≠ true → f j b = f i b := by
      intro j hj
      have e : (fun k => b (Equiv.swap i j k)) = b := by
        funext k
        have h' : b j = b i := by simp [Bool.eq_false_iff.mpr hj,Bool.eq_false_iff.mpr hi]
        rw [Equiv.swap_apply_def]
        split
        · subst k; exact h'
        · split
          · subst k; exact h'.symm
          · rfl
      simpa only [e,Equiv.swap_apply_left] using (equiv b (Equiv.swap i j) i).symm
    let s := univ.filter fun j => b j ≠ true
    have eq : ∑ j, f j b = ∑ _j ∈ s, f i b := by
      unfold s
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      split
      · exact same j (by assumption)
      · exact on j (by by_contra ne; contradiction)
    rw [zero,sum_const,nsmul_eq_mul] at eq
    have pos := card_pos.mpr (show s.Nonempty from ⟨i, by simp [s,hi]⟩)
    exact (mul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast pos.ne')

end Congestion

import BBlock

/-! Recover the balance from the last full start, then show that
even before correcting for a shortage the balance is nonnegative. -/

noncomputable section
namespace Shaving
open Finset

variable {p : Data} {s t i : ℕ} {a : Rule} {z : Bool}

lemma next_level (p : Data) (a : Rule) (z : Bool) (i : ℕ) :
    (state p a z (i+1)).1 = min p.B ((state p a z i).1 - net p a z (state p a z i).2 i) :=
  by rw [state]; rfl

lemma next_start (p : Data) (a : Rule) (z : Bool) (i : ℕ) :
    (state p a z (i+1)).2 =
      if (state p a z (i+1)).1 = p.B then i+1 else (state p a z i).2 :=
  by rw [state]

lemma balance (p : Data) (a : Rule) (z : Bool) (hi : i ≤ p.n)
    (he : (state p a z i).2 = s) :
    s ≤ i ∧ (state p a z i).1 ≤ p.B ∧
    (state p a z i).1 = p.B - ∑ j ∈ Ico s i, net p a z s j ∧
    (s < i → 0 ≤ p.d s - plan p a z s s) := by
  induction i generalizing s with
  | zero =>
    change 0 = s at he
    subst s
    simp [state]
  | succ i ih =>
    have step := next_level p a z i
    rw [next_start] at he
    by_cases eq : (state p a z (i+1)).1 = p.B
    · rw [ite_eq_left eq] at he
      subst s
      simp [eq]
    rw [ite_eq_right eq] at he
    obtain ⟨h,_,e,l⟩ := ih (by omega) he
    rw [he] at step
    have lt : (state p a z i).1 - net p a z s i < p.B := by
      by_contra! hle
      exact eq (step.trans (min_eq_left hle))
    rw [min_eq_right lt.le] at step
    refine ⟨h.trans (Nat.le_succ _), step.trans_le lt.le, ?_, fun _ => ?_⟩
    · rw [inc_top _ h, step, e]
      ring
    rcases h.eq_or_lt with rfl | h'
    · simp only [Ico_self, sum_empty, sub_zero] at e
      by_contra! neg
      have hn : net p a z s s ≤ 0 := max_le neg.le
        (mul_nonpos_of_nonneg_of_nonpos (p.eff _ hi).1.le neg.le)
      linarith only [e,lt,hn]
    · exact l h'

lemma no_shortage (p : Data) (a : Rule) (z : Bool) (hi : i < p.n) :
    net p a z (state p a z i).2 i ≤ (state p a z i).1 := by
  generalize he : (state p a z i).2 = s
  obtain ⟨h,_,e,l⟩ := balance p a z hi.le he
  by_cases good : 0 ≤ p.d s - plan p a z s s
  · have bound := block p a z (Nat.lt_succ_of_le h) hi good
    rw [inc_top _ h] at bound
    linarith
  have si : s = i := h.eq_or_lt.resolve_right (mt l good)
  subst si
  simp only [Ico_self, sum_empty, sub_zero] at e
  rw [e]
  refine le_trans ?_ p.capacity
  exact max_le (le_of_not_ge good)
    (mul_nonpos_of_nonneg_of_nonpos (p.eff _ hi).1.le (le_of_not_ge good))

lemma level_in_range (p : Data) (a : Rule) (z : Bool) (hi : i ≤ p.n) :
    0 ≤ (state p a z i).1 ∧ (state p a z i).1 ≤ p.B := by
  cases i with
  | zero => exact ⟨p.capacity, le_rfl⟩
  | succ i =>
    rw [next_level]
    exact ⟨le_min p.capacity (sub_nonneg.mpr (no_shortage p a z hi)),min_le_left _ _⟩

end Shaving

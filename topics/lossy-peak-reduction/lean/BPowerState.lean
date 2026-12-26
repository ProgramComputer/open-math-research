import BPowerBlock

/-! Recover the balance from the last full start, then show that
even before correcting for a shortage the balance is nonnegative. -/

noncomputable section
namespace Shaving.Power
open Finset

variable {p : Device} {s t i : ℕ} {a : Rule}

lemma next_level (p : Device) (a : Rule) (i : ℕ) :
    (run p a (i+1)).1 = min p.B ((run p a i).1 - cost p a (run p a i).2 i) :=
  by rw [run]; rfl

lemma next_start (p : Device) (a : Rule) (i : ℕ) :
    (run p a (i+1)).2 =
      if (run p a (i+1)).1 = p.B then i+1 else (run p a i).2 :=
  by rw [run]

lemma balance (p : Device) (a : Rule) (hi : i ≤ p.n)
    (he : (run p a i).2 = s) :
    s ≤ i ∧ (run p a i).1 ≤ p.B ∧
    (run p a i).1 = p.B - ∑ j ∈ Ico s i, cost p a s j ∧
    (s < i → 0 ≤ p.d s - draw p a s s) := by
  induction i generalizing s with
  | zero =>
    change 0 = s at he
    subst s
    simp [run]
  | succ i ih =>
    have step := next_level p a i
    rw [next_start] at he
    by_cases eq : (run p a (i+1)).1 = p.B
    · rw [ite_eq_left eq] at he
      subst s
      simp [eq]
    rw [ite_eq_right eq] at he
    obtain ⟨h,_,e,l⟩ := ih (by omega) he
    rw [he] at step
    have lt : (run p a i).1 - cost p a s i < p.B := by
      by_contra! hle
      exact eq (step.trans (min_eq_left hle))
    rw [min_eq_right lt.le] at step
    refine ⟨h.trans (Nat.le_succ _), step.trans_le lt.le, ?_, fun _ => ?_⟩
    · rw [inc_top _ h, step, e]
      ring
    rcases h.eq_or_lt with rfl | h'
    · simp only [Ico_self, sum_empty, sub_zero] at e
      by_contra! neg
      have hn : cost p a s s ≤ 0 := (increasing (p.law s hi) neg.le).trans_eq
        ((p.law s hi).2.1 _ le_rfl)
      linarith only [e,lt,hn]
    · exact l h'

lemma no_shortage (p : Device) (a : Rule) (hi : i < p.n) :
    cost p a (run p a i).2 i ≤ (run p a i).1 := by
  generalize he : (run p a i).2 = s
  obtain ⟨h,_,e,l⟩ := balance p a hi.le he
  by_cases good : 0 ≤ p.d s - draw p a s s
  · have bound := paid p a (Nat.lt_succ_of_le h) hi good
    rw [inc_top _ h] at bound
    linarith
  have si : s = i := h.eq_or_lt.resolve_right (mt l good)
  subst si
  simp only [Ico_self, sum_empty, sub_zero] at e
  rw [e]
  refine le_trans ?_ p.capacity
  exact (increasing (p.law s hi) (le_of_not_ge good)).trans_eq ((p.law s hi).2.1 _ le_rfl)

lemma level_in_range (p : Device) (a : Rule) (hi : i ≤ p.n) :
    0 ≤ (run p a i).1 ∧ (run p a i).1 ≤ p.B := by
  cases i with
  | zero => exact ⟨p.capacity, le_rfl⟩
  | succ i =>
    rw [next_level]
    exact ⟨le_min p.capacity (sub_nonneg.mpr (no_shortage p a hi)),min_le_left _ _⟩

end Shaving.Power

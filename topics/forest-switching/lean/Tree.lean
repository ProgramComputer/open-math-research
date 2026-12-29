import ForestClaim

namespace Forest
open Node

def work (s : State) := 3*s.a + 2*s.c + s.b

theorem horizon {s : State} {w : List Node} (h : feasible s w) : w.length = work s := by
  induction w generalizing s with
  | nil =>
    obtain ⟨a,c,b⟩ := h
    simp [work,a,c,b]
  | cons j w ih =>
    obtain ⟨h,g⟩ := h
    rw [List.length_cons,ih g]
    cases j <;> simp only [work,serve,lengthAt] at * <;> omega

/-- The cost in the last period's currency. For one period the
undiscounted charge is used. Every preceding period doubles the weight. -/
def ticks : State → List Node → ℕ
  | _, [] => 0
  | s, j::w => (fee s j + load s)*2^w.length + ticks (serve s j) w

/-- Prefix search. Once accrued charges exceed the candidate's cost,
all continuations are strictly worse. At full depth check the entire
sequence in reverse order, as stored during the search. -/
def check : ℕ → State → ℕ → List Node → Bool
  | 0, _, c, rev => decide (83605 < c) || decide (rev.reverse = winner)
  | n+1, s, c, rev =>
    if 83605 < c then true else
      let branch := fun j => if 0 < lengthAt s j then
          check n (serve s j) (c+(fee s j+load s)*2^n) (j::rev)
        else true
      branch A && branch C && branch B

theorem correct {n : ℕ} {s : State} {c : ℕ} {rev : List Node}
    (ok : check n s c rev = true) {w : List Node}
    (h : feasible s w) (len : w.length = n) :
    83606 ≤ c + ticks s w ∨ rev.reverse ++ w = winner := by
  induction w generalizing s c rev n with
  | nil =>
    obtain rfl : n = 0 := len.symm
    simp only [check,Bool.or_eq_true,decide_eq_true_eq] at ok
    simp only [ticks,Nat.add_zero,List.append_nil]
    exact ok
  | cons j w ih =>
    subst n
    obtain ⟨hj,hw⟩ := h
    by_cases hc : 83605 < c
    · exact Or.inl (le_trans hc (Nat.le_add_right _ _))
    simp only [List.length_cons,check,hc,↓reduceIte,Bool.and_eq_true] at ok
    have sub : check w.length (serve s j) (c+(fee s j+load s)*2^w.length) (j::rev) = true := by
      cases j
      · simpa only [hj,↓reduceIte] using ok.1.1
      · simpa only [hj,↓reduceIte] using ok.1.2
      · simpa only [hj,↓reduceIte] using ok.2
    simpa only [ticks,Nat.add_assoc,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append] using ih sub hw rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem searched : check 12 start 0 [] = true := by decide +kernel

theorem separation {w : List Node} (h : feasible start w) (ne : w ≠ winner) :
    83606 ≤ ticks start w := by
  have len : w.length = 12 := (horizon h).trans (by rfl)
  have g := correct searched h len
  simpa [ne] using g

theorem winner_feasible : feasible start winner := by
  simp [feasible,serve,start,winner,lengthAt]

theorem exact_ticks : ticks start winner = 83605 := by decide +kernel

end Forest

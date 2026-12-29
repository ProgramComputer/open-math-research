import DelayClaim

namespace Delay
open Node

/-- A bound may also specify the only suffix allowed to attain it.
We request this extra information only along the proposed optimum. -/
def Safe (s : State) (v : Nat) (u : Option (List Node)) : Prop :=
  ∀ w, feasible s w → v ≤ cost s w ∧ (v = cost s w → u = none ∨ u = some w)

def Branch (s : State) (j : Node) (v : Nat) (u : Option (List Node)) : Prop :=
  ∀ w, feasible s (j::w) →
    v ≤ cost s (j::w) ∧ (v = cost s (j::w) → u = none ∨ u = some (j::w))

theorem terminal : Safe ⟨0,0,0,0,some D⟩ 0 (some []) := by
  intro w h
  cases w with
  | nil => exact ⟨Nat.le_refl _,fun _ => .inr rfl⟩
  | cons j w =>
    have g : 0 < lengthAt ⟨0,0,0,0,some D⟩ j := h.1
    cases j <;> exact False.elim ((Nat.lt_irrefl 0) g)

variable {s : State} {j : Node} {v n : Nat} {u q : Option (List Node)}

theorem off (empty : lengthAt s j = 0) : Branch s j v u := by
  intro w h
  have hp : 0 < lengthAt s j := h.1
  exact False.elim (Nat.ne_of_gt hp empty)

theorem live (child : Safe (serve s j) n q)
    (test : v < charge s j + n ∨
      (v = charge s j + n ∧ (u = none ∨ (q ≠ none ∧ u = q.map (List.cons j))))) :
    Branch s j v u := by
  intro w h
  obtain ⟨lo,hi⟩ := child w h.2
  change v ≤ charge s j + cost (serve s j) w ∧
    (v = charge s j + cost (serve s j) w → _)
  have le := Nat.add_le_add_left lo (charge s j)
  rcases test with lt | ⟨eq,r⟩
  · have strict := Nat.lt_of_lt_of_le lt le
    exact ⟨Nat.le_of_lt strict, fun bad => False.elim (Nat.ne_of_lt strict bad)⟩
  · refine ⟨eq ▸ le, fun hcost => ?_⟩
    rcases r with u0 | ⟨nq,uq⟩
    · exact Or.inl u0
    have e := (hi (Nat.add_left_cancel (eq.symm.trans hcost))).resolve_left nq
    exact Or.inr (by rw [uq,e]; rfl)

theorem combine (pos : ¬ (s.a = 0 ∧ s.c = 0 ∧ s.b = 0 ∧ s.d = 0))
    (a : Branch s A v u) (c : Branch s C v u)
    (b : Branch s B v u) (d : Branch s D v u) : Safe s v u := by
  intro w h
  cases w with
  | nil => exact False.elim (pos h)
  | cons j w =>
    cases j
    · exact a w h
    · exact c w h
    · exact b w h
    · exact d w h

end Delay

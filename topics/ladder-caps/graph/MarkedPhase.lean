import MarkedValidity

namespace LadderMark

open Six

/-- The single marked interval is tracked separately from connectivity. -/
inductive Phase
  | before | during | after
  deriving DecidableEq, Repr

def Phase.next (p : Phase) (m : Mask) : Option Phase :=
  if m = (false,false) then some (if p = .before then .before else .after)
  else if p = .after then none else some .during

noncomputable def phaseAt (R : Piece) (n : ℕ) : Phase := by
  classical
  exact if ∃ r : Bool, usesSite R (n,r) then .during
    else if ∃ j ≤ n, ∃ r : Bool, usesSite R (j,r) then .after else .before

theorem mask_ne_empty_iff {R : Piece} {n : ℕ} :
    maskAt R n ≠ (false,false) ↔ ∃ r : Bool, usesSite R (n,r) := by
  classical
  rw [ne_eq,maskAt_empty_iff]
  push Not
  rfl

theorem phase_initial (R : Piece) :
    phaseAt R 0 = if maskAt R 0 = (false,false) then .before else .during := by
  classical
  by_cases h : maskAt R 0 = (false,false)
  · have H := maskAt_empty_iff.mp h
    simp [phaseAt,h,H]
  · simp [phaseAt,h,mask_ne_empty_iff.mp h]

/-- The literal mark support may be empty before the mark and after it.
Convexity rules out a transition from the phase after the mark back to
the marked phase. -/
theorem literal_phase_next {R : Piece} {n N : ℕ} (hR : R ⊆ grid N) (hC : Connected R) :
    (phaseAt R n).next (maskAt R (n+1)) = some (phaseAt R (n+1)) := by
  classical
  by_cases h₁ : ∃ r : Bool, usesSite R (n+1,r)
  · have hm := mask_ne_empty_iff.mpr h₁
    have hn : phaseAt R n ≠ .after := by
      by_cases hb : ∃ r : Bool, usesSite R (n,r)
      · simp [phaseAt,hb]
      · have hNo : ¬ ∃ j ≤ n, ∃ r : Bool, usesSite R (j,r) := by
          rintro ⟨j,hj,hs⟩
          exact hb (connected_column_convex hR hC hj (Nat.le_succ n) hs h₁)
        simp only [phaseAt,if_neg hb,if_neg hNo]
        decide
    rw [Phase.next,if_neg hm,if_neg hn]
    simp only [phaseAt,if_pos h₁]
  · have hn : maskAt R (n+1) = (false,false) :=
      maskAt_empty_iff.mpr (fun r h => h₁ ⟨r,h⟩)
    by_cases hPrev : ∃ j ≤ n, ∃ r : Bool, usesSite R (j,r)
    · have hPrev' : ∃ j ≤ n+1, ∃ r : Bool, usesSite R (j,r) := by
        obtain ⟨j,hj,hs⟩ := hPrev
        exact ⟨j,hj.trans (Nat.le_succ _),hs⟩
      have hOld : phaseAt R n ≠ .before := by
        by_cases ha : ∃ r : Bool, usesSite R (n,r)
        · simp only [phaseAt,if_pos ha]
          decide
        · simp only [phaseAt,if_neg ha,if_pos hPrev]
          decide
      rw [Phase.next,if_pos hn,if_neg hOld]
      simp only [phaseAt,if_neg h₁,if_pos hPrev']
    · have hPrev' : ¬ ∃ j ≤ n+1, ∃ r : Bool, usesSite R (j,r) := by
        rintro ⟨j,hj,hs⟩
        by_cases h : j = n+1
        · exact h₁ (h ▸ hs)
        · exact hPrev ⟨j,by omega,hs⟩
      have hEmpty : ¬ ∃ r : Bool, usesSite R (n,r) := fun h => hPrev ⟨n,le_rfl,h⟩
      have hOld : phaseAt R n = .before := by
        simp only [phaseAt,if_neg hEmpty,if_neg hPrev]
      rw [Phase.next,if_pos hn,if_pos hOld]
      simp only [phaseAt,if_neg h₁,if_neg hPrev']

#print axioms phase_initial
#print axioms literal_phase_next

end LadderMark

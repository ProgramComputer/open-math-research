import NonOpening

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

/-- The second estimate holds for every scale in (1/2,2/3).
At the next opening the proof can choose whichever previous
scale makes the fitting constraint strict. -/
structure State (W C : Bins) : Prop where
  hw : Valid W
  hc : Valid C
  volume : W.sum = C.sum
  count : 2*num C ≤ 3*num W
  scores : ∀ a, Account a W C

theorem emptyState : State 0 0 := by
  have e : Valid 0 := by
    refine ⟨by simp [UnitLoads],?_⟩
    intro u R h
    have g := congrArg num h
    rw [num_zero,num_cons] at g
    linarith [num_nonneg R]
  exact ⟨e,e,rfl,by simp,fun a => resetAccount a (by simp) (by simp)⟩

theorem State.next (h : State W C) (hx : 0 < x) (k : x ≤ 1) (m : Step true x W U)
    (j : Step false x C L) : State U L := by
  have hw := m.valid h.hw hx k
  have vol : U.sum = C.sum+x := by rw [m.volume,h.volume]
  suffices e : 2*num L ≤ 3*num U ∧ ∀ a, Account a U L from
    ⟨hw,j.valid h.hc hx k,by rw [vol,j.volume],e.1,e.2⟩
  cases j with
  | start _ hf =>
    rcases le_or_gt x (1/3) with t|t
    · exact ⟨tiny_count hf t hw m.positive vol,fun a => tiny_account a hf t h.hw hw m vol⟩
    refine ⟨?_,fun a => accountOp a h.hw h.scores hf t m⟩
    rcases le_or_gt x (1/2) with l|l
    · exact lastMiddle h.scores hf t l m
    exact lastLarge h.hc.sep h.scores hf l m
  | add v R _ _ =>
    refine ⟨?_,fun a => stepPaid h.hw h.hc m (h.scores a) h.count hx⟩
    have q := h.count
    rw [num_cons] at q ⊢
    linarith [m.count]

theorem upper (xs : List ℝ) (W C : Bins) (ok : ∀ x ∈ xs, 0 < x ∧ x ≤ 1)
    (m : Packs true xs 0 W) (j : Packs false xs 0 C) : 2 * C.card ≤ 3 * W.card := by
  suffices e : ∀ A B : Bins, State A B → Packs true xs A W →
      Packs false xs B C → State W C by
    have count := (e 0 0 emptyState m j).count
    unfold num at count
    exact_mod_cast count
  clear m j
  induction xs with
  | nil => intro A B h m j; cases m; cases j; exact h
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    intro A B h m j
    cases m with
    | cons p r =>
      cases j with
      | cons q l => exact ih ok.2 _ _ (h.next ok.1.1 ok.1.2 p q) r l

end WorstFit
end

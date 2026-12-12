import MarkedEncoding
import MarkedEndpoints

namespace LadderMark
open Six

/-- Geometric data of a trace, indexed by the number of columns after
the initial rung. -/
inductive Trace : ℕ → Type
  | initial (mask : Mask) (rung : Bool) : Trace 0
  | extend {n : ℕ} (prev : Trace n) (mask : Mask) (choice : Choice) : Trace (n+1)

def Trace.mask : {n : ℕ} → Trace n → Mask
  | _, .initial mask _ | _, .extend _ mask _ => mask

def Choice.restrictMask (c : Choice) (old new : Mask) (red : Bool) : Choice :=
  (c.1 && (old.has false == red),
   c.2.1 && (old.has true == red),
   c.2.2 && (new.has false == red))

theorem restrict_eq_restrictMask (c : Choice) (W R : Piece) (old new : Mask)
    (n : ℕ) (red : Bool) :
    c.restrict (observeColors W R old n) new red = c.restrictMask old new red := by
  simp [Choice.restrict,Choice.restrictMask,observeColors_marked]

def Trace.piece (red : Bool) : {n : ℕ} → Trace n → Piece
  | _, .initial m r => firstGraph m r red
  | n+1, .extend prev m c =>
    (c.restrictMask prev.mask m red).append n (prev.piece red)

theorem Trace.piece_subset_grid (red : Bool) {n : ℕ} (trace : Trace n) :
    trace.piece red ⊆ grid (n+1) := by
  induction trace with
  | initial m r =>
    unfold Trace.piece firstGraph
    cases h : r && (m.has false == red) <;> simp [h,insertIf,grid]
  | extend _ _ _ hprev =>
    exact append_subset_grid hprev _

/-- Read the selected edges in geometric column order. Marked masks are
determined by the vertices incident to selected red edges. -/
noncomputable def encode (R W : Piece) : (n : ℕ) → Trace n
  | 0 => .initial (maskAt R 0) (decide (rung 0 ∈ R ∪ W))
  | n+1 => .extend (encode R W n) (maskAt R (n+1)) (choiceAt (R ∪ W) n)

theorem encode_mask (R W : Piece) (n : ℕ) :
    (encode R W n).mask = maskAt R n := by cases n <;> rfl

private theorem prefix_zero_singleton {A : Piece} {N : ℕ} (hA : A ⊆ grid N) :
    prefixEdges A 0 = insertIf (rung 0) ∅ (decide (rung 0 ∈ A)) := by
  ext e
  rw [mem_insertIf]
  simp only [decide_eq_true_eq,Finset.notMem_empty,or_false]
  constructor
  · intro he
    have h := prefix_subset_grid hA he
    simp only [grid,Finset.mem_singleton] at h
    exact ⟨h ▸ (mem_prefixEdges.mp he).1,h⟩
  · rintro ⟨h,rfl⟩
    exact mem_prefixEdges.mpr ⟨h,by simp [rung],by simp [rung]⟩

private theorem first_choice_bits {R W : Piece} (h : ¬ meets R W) :
    (decide (rung 0 ∈ R ∪ W) && ((maskAt R 0).has false == true)) =
       decide (rung 0 ∈ R) ∧
    (decide (rung 0 ∈ R ∪ W) && ((maskAt R 0).has false == false)) =
       decide (rung 0 ∈ W) := by
  have hl : touches (rung 0) (0,false) := Or.inl rfl
  have hs (hr : rung 0 ∈ R) : (maskAt R 0).has false = true :=
    maskAt_has.mpr ⟨_,hr,hl⟩
  have ht (hw : rung 0 ∈ W) : (maskAt R 0).has false = false := by
    cases hR : (maskAt R 0).has false
    · rfl
    · exact False.elim (h ⟨_,maskAt_has.mp hR,⟨_,hw,hl⟩⟩)
  by_cases hr : rung 0 ∈ R
  · have hn : rung 0 ∉ W := fun hw => h ⟨_,⟨_,hr,hl⟩,⟨_,hw,hl⟩⟩
    simp [Finset.mem_union,hr,hn,hs hr]
  · by_cases hw : rung 0 ∈ W <;> simp [Finset.mem_union,hr,hw,ht]

/-- Reading and reconstructing the trace recovers both literal colored
edge subsets, so distinct colored subsets have distinct traces. -/
theorem encode_recovers_prefixes {R W : Piece} {N : ℕ}
    (hR : R ⊆ grid N) (hW : W ⊆ grid N) (hD : ¬ meets R W) (n : ℕ) :
    (encode R W n).piece true = prefixEdges R n ∧
    (encode R W n).piece false = prefixEdges W n := by
  induction n with
  | zero =>
    change firstGraph (maskAt R 0) (decide (rung 0 ∈ R ∪ W)) true = prefixEdges R 0 ∧
      firstGraph (maskAt R 0) (decide (rung 0 ∈ R ∪ W)) false = prefixEdges W 0
    have hb := first_choice_bits hD
    exact ⟨by rw [firstGraph,hb.1,prefix_zero_singleton hR],
      by rw [firstGraph,hb.2,prefix_zero_singleton hW]⟩
  | succ n ih =>
    have hchoice := restrict_literal_choice (n := n) hD
    dsimp only at hchoice
    simp only [restrict_eq_restrictMask] at hchoice
    simp only [encode,Trace.piece]
    rw [encode_mask,ih.1,ih.2,hchoice.1,hchoice.2,prefix_append_choice hR,
      prefix_append_choice hW]
    exact ⟨rfl,rfl⟩

theorem encode_inj {R W r w : Piece} {n : ℕ}
    (hR : R ⊆ grid (n+1)) (hW : W ⊆ grid (n+1)) (hD : ¬ meets R W)
    (hr : r ⊆ grid (n+1)) (hw : w ⊆ grid (n+1)) (hd : ¬ meets r w)
    (e : encode R W n = encode r w n) : R = r ∧ W = w := by
  have h₁ := encode_recovers_prefixes hR hW hD n
  have h₂ := encode_recovers_prefixes hr hw hd n
  rw [prefix_of_full_grid hR,prefix_of_full_grid hW] at h₁
  rw [prefix_of_full_grid hr,prefix_of_full_grid hw] at h₂
  rw [e] at h₁
  exact ⟨h₁.1.symm.trans h₂.1,h₁.2.symm.trans h₂.2⟩

#print axioms encode_recovers_prefixes

end LadderMark

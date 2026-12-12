import MarkedTrace

namespace LadderMark
open Six

/-- The color of a particular site in the encoded trace. -/
def Trace.color : {n : ℕ} → Trace n → Site → Bool
  | _, .initial m _, v => m.has v.2
  | n+1, .extend prev m _, v => if v.1 = n+1 then m.has v.2 else prev.color v

theorem Trace.color_front {n : ℕ} (s : Trace n) (r : Bool) :
    s.color (n,r) = s.mask.has r := by cases s <;> simp [Trace.color,Trace.mask]

/-- Every selected rung or rail has endpoints of one color. -/
def Trace.monochromatic : {n : ℕ} → Trace n → Prop
  | _, .initial m r => r = true → m.has false = m.has true
  | _, .extend prev m c =>
      prev.monochromatic ∧
      (c.1 = true → prev.mask.has false = m.has false) ∧
      (c.2.1 = true → prev.mask.has true = m.has true) ∧
      (c.2.2 = true → m.has false = m.has true)

private theorem selected_edge_color {n : ℕ} (s : Trace n) (r red : Bool)
    (h : (s.mask.has r == red) = true) : s.color (n,r) = red := by
  rw [s.color_front]
  exact beq_iff_eq.mp h

/-- Each endpoint of an edge of either selected color has that color in
the literal word of mark masks. -/
theorem Trace.edge_has_color {n : ℕ} (tr : Trace n) (h : tr.monochromatic)
    (red : Bool) (e : Edge) (he : e ∈ tr.piece red) :
    tr.color e.1 = red ∧ tr.color e.2 = red := by
  induction tr with
  | initial m r =>
    unfold Trace.piece firstGraph at he
    rw [mem_insertIf] at he
    simp only [Finset.notMem_empty,or_false,Bool.and_eq_true,beq_iff_eq] at he
    obtain ⟨⟨hs,hColor⟩,rfl⟩ := he
    exact ⟨hColor,(h hs).symm.trans hColor⟩
  | @extend n prev m c IH =>
    change prev.monochromatic ∧ _ at h
    change e ∈ (c.restrictMask prev.mask m red).append n (prev.piece red) at he
    simp only [Choice.append,Choice.restrictMask,mem_insertIf,Bool.and_eq_true,beq_iff_eq] at he
    rcases he with ⟨⟨hr,hc⟩,rfl⟩ | ⟨⟨ht,hc⟩,rfl⟩ | ⟨⟨hf,hc⟩,rfl⟩ | he
    · exact ⟨by simpa [rung,Trace.color] using hc, by
        simpa [rung,Trace.color] using (h.2.2.2 hr).symm.trans hc⟩
    · have hsucc : n ≠ n+1 := Nat.ne_of_lt (Nat.lt_succ_self _)
      have hcOld : prev.color (n,true) = red := (prev.color_front true).trans hc
      exact ⟨by simpa [rail,Trace.color,hsucc] using hcOld, by
        simpa [rail,Trace.color] using (h.2.2.1 ht).symm.trans hc⟩
    · have hsucc : n ≠ n+1 := Nat.ne_of_lt (Nat.lt_succ_self _)
      have hcOld : prev.color (n,false) = red := (prev.color_front false).trans hc
      exact ⟨by simpa [rail,Trace.color,hsucc] using hcOld, by
        simpa [rail,Trace.color] using (h.2.1 hf).symm.trans hc⟩
    · have hh := IH h.1 he
      have lt := grid_endpoints_lt (prev.piece_subset_grid red he)
      have he1 := Nat.ne_of_lt lt.1
      have he2 := Nat.ne_of_lt lt.2
      simpa [Trace.color,he1,he2] using hh

theorem Trace.usesSite_has_color {n : ℕ} (tr : Trace n) (h : tr.monochromatic)
    (red : Bool) (v : Site) (hv : usesSite (tr.piece red) v) :
    tr.color v = red := by
  obtain ⟨e,he,ht⟩ := hv
  have hNew := tr.edge_has_color h red e he
  rcases ht with rfl|rfl
  · exact hNew.1
  · exact hNew.2

theorem Trace.disjoint_colors {n : ℕ} (tr : Trace n) (h : tr.monochromatic) :
    ¬ meets (tr.piece true) (tr.piece false) := by
  rintro ⟨v,ht,hf⟩
  have hp := (tr.usesSite_has_color h true v ht).symm.trans (tr.usesSite_has_color h false v hf)
  contradiction

#print axioms Trace.disjoint_colors

end LadderMark

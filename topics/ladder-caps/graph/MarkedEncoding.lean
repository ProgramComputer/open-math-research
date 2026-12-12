import MarkedValidity

namespace LadderMark

open Six

private theorem Bool.eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem disjoint_incidence {A B : Piece} {e : Edge} {v : Site}
    (h : ¬ meets A B) (he : e ∈ B) (hv : touches e v) : ¬ usesSite A v :=
  fun hA => h ⟨v,hA,⟨e,he,hv⟩⟩

private theorem edge_mark_iff {A B : Piece} (h : ¬ meets A B) {e : Edge} (he : e ∈ A ∪ B) :
    usesSite A e.1 ↔ usesSite A e.2 := by
  rcases Finset.mem_union.mp he with he|he
  · have h₁ : usesSite A e.1 := ⟨e,he,Or.inl rfl⟩
    have h₂ : usesSite A e.2 := ⟨e,he,Or.inr rfl⟩
    simp [h₁,h₂]
  · have h₁ := disjoint_incidence h he (Or.inl rfl)
    have h₂ := disjoint_incidence h he (Or.inr rfl)
    simp [h₁,h₂]

theorem mono_iff_color_match (b : Boundary) (m : Mask) (c : Choice) :
    mono b m c = true ↔
      (c.1 = true → b.marked false = m.has false) ∧
      (c.2.1 = true → b.marked true = m.has true) ∧
      (c.2.2 = true → m.has false = m.has true) := by
  rcases c with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> simp [mono, Choice.edges, color]

theorem observeColors_marked (W R : Piece) (m : Mask) (n : ℕ) (r : Bool) :
    (observeColors W R m n).marked r = m.has r := pack_marked _ _ _ _

/-- Choosing the support of the red edges as the mark mask makes every
selected ladder edge monochromatic. This holds independently of the prefix
states computed for the two colors. -/
theorem mono_literal_choice {R W : Piece} {n : ℕ} (h : ¬ meets R W) :
    mono (observeColors (prefixEdges W n) (prefixEdges R n) (maskAt R n) n)
      (maskAt R (n+1)) (choiceAt (R ∪ W) n) = true := by
  rw [mono_iff_color_match]
  simp only [choiceAt, decide_eq_true_eq, observeColors_marked]
  refine ⟨?_, ?_, ?_⟩
  · intro he
    apply Bool.eq_of_true_iff
    rw [maskAt_has, maskAt_has]
    exact edge_mark_iff h he
  · intro he
    apply Bool.eq_of_true_iff
    rw [maskAt_has, maskAt_has]
    exact edge_mark_iff h he
  · intro he
    apply Bool.eq_of_true_iff
    rw [maskAt_has, maskAt_has]
    exact edge_mark_iff h he

private theorem bit_color {R W : Piece} {e : Edge} (h : ¬ meets R W) (b : Bool)
    (hb : b = true ↔ usesSite R e.1) :
    (decide (e ∈ R ∪ W) && (b == true)) = decide (e ∈ R) ∧
    (decide (e ∈ R ∪ W) && (b == false)) = decide (e ∈ W) := by
  constructor
  · apply Bool.eq_of_true_iff
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hb, Finset.mem_union]
    constructor
    · rintro ⟨(hr|hw),hs⟩
      · exact hr
      · exact (disjoint_incidence h hw (Or.inl rfl) hs).elim
    · exact fun hr => ⟨Or.inl hr,⟨e,hr,Or.inl rfl⟩⟩
  · apply Bool.eq_of_true_iff
    have hb' : b = false ↔ ¬ usesSite R e.1 := by rw [← hb]; cases b <;> simp
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hb', Finset.mem_union]
    constructor
    · rintro ⟨(hr|hw),hs⟩
      · exact (hs ⟨e,hr,Or.inl rfl⟩).elim
      · exact hw
    · exact fun hw => ⟨Or.inr hw,disjoint_incidence h hw (Or.inl rfl)⟩

/-- Restricting a literal column choice to a color recovers the three
bits selected by the edge subset of that color. -/
theorem restrict_literal_choice {R W : Piece} {n : ℕ} (h : ¬ meets R W) :
    let b := observeColors (prefixEdges W n) (prefixEdges R n) (maskAt R n) n
    let c := choiceAt (R ∪ W) n
    c.restrict b (maskAt R (n+1)) true = choiceAt R n ∧
    c.restrict b (maskAt R (n+1)) false = choiceAt W n := by
  have h₁ := bit_color h ((maskAt R n).has false) (e := rail n false) maskAt_has
  have h₂ := bit_color h ((maskAt R n).has true) (e := rail n true) maskAt_has
  have h₃ := bit_color h ((maskAt R (n+1)).has false) (e := rung (n+1)) maskAt_has
  simp only [Choice.restrict, choiceAt, observeColors_marked]
  exact ⟨Prod.ext h₁.1 (Prod.ext h₂.1 h₃.1), Prod.ext h₁.2 (Prod.ext h₂.2 h₃.2)⟩

#print axioms restrict_literal_choice

end LadderMark

namespace LadderMark
open Six

private theorem and_eq_true {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem tied_prefix_forces_both_marks {R : Piece} {n : ℕ}
    (h : tied (prefixEdges R n) (n,false) (n,true)) :
    maskAt R n = (true,true) := by
  have hp (i : Bool) : usesSite (prefixEdges R n) (n,i) := by
    cases i
    · apply (observe_active_iff _ (n,false) (n,true) false).mp
      simp [observe,h,whiteAt]
    · apply (observe_active_iff _ (n,false) (n,true) true).mp
      simp [observe,h,whiteAt]
  have hq (i : Bool) : (maskAt R n).has i = true := by
    obtain ⟨e,he,hv⟩ := hp i
    exact maskAt_has.mpr ⟨e,prefixEdges_subset R n he,hv⟩
  exact Prod.ext (hq false) (hq true)

/-- The literal colored configuration never drops a marked component
before the last marked column, and may leave that column with only one. -/
theorem persists_literal_choice {R W : Piece} {n N : ℕ}
    (hR : R ⊆ grid N) (hC : Connected R) :
    persists (observeColors (prefixEdges W n) (prefixEdges R n) (maskAt R n) n)
      (maskAt R (n+1)) (choiceAt (R ∪ W) n) = true := by
  let b := observeColors (prefixEdges W n) (prefixEdges R n) (maskAt R n) n
  let r := observe (prefixEdges R n) (n,false) (n,true)
  let c := choiceAt (R ∪ W) n
  have hM (i : Bool) : b.marked i = true ↔ usesSite R (n,i) :=
    (show b.marked i = (maskAt R n).has i from observeColors_marked _ _ _ _ _) ▸ maskAt_has
  have hJ : ((b.marked false && b.marked true && b.joined') = true) ↔
      (maskAt R n = (true,true) ∧ tiedState r = true) := pack_joined_red_iff _ _ _
  have hc₁ (hr : rail n false ∈ R) : c.1 = true :=
    decide_eq_true (Finset.mem_union_left _ hr)
  have hc₂ (hr : rail n true ∈ R) : c.2.1 = true :=
    decide_eq_true (Finset.mem_union_left _ hr)
  change persists b (maskAt R (n+1)) c = true
  simp only [persists, beq_iff_eq]
  by_cases hm : maskAt R (n+1) = (false,false)
  · rw [if_pos hm]
    by_cases hf : (b.marked false && b.marked true) = true
    · obtain ⟨h₁,h₂⟩ := and_eq_true.mp hf
      have hs₁ := (hM false).mp h₁
      have hs₂ := (hM true).mp h₂
      have hr_full := prefix_full_at_exit hR hC ⟨false,hs₁⟩ (maskAt_empty_iff.mp hm)
      have he : tied (prefixEdges R n) (n,false) (n,true) :=
        hr_full.symm ▸ tied_of_connected hC hs₁ hs₂
      have he' := hJ.mpr ⟨tied_prefix_forces_both_marks he,tiedState_observe_iff.mpr he⟩
      rw [hf, (and_eq_true.mp he').2]; rfl
    · have hf' : (b.marked false && b.marked true) = false := by
        cases hf'' : (b.marked false && b.marked true)
        · rfl
        · exact (hf hf'').elim
      rw [hf']; rfl
  · rw [if_neg hm]
    have hN : ∃ i : Bool, usesSite R (n+1,i) := by
      by_contra! hn
      exact hm (maskAt_empty_iff.mpr hn)
    by_cases hj : (b.marked false && b.marked true && b.joined') = true
    · rw [if_pos hj]
      have hs := (hM false).mp (and_eq_true.mp (and_eq_true.mp hj).1).1
      rcases old_mark_continues hR hC hN hs with hR' | ⟨_,hR'⟩
      · simp [hc₁ hR']
      · simp [hc₂ hR']
    · rw [if_neg hj]
      have forced (i : Bool) (hi : b.marked i = true) : rail n i ∈ R := by
        rcases old_mark_continues hR hC hN ((hM i).mp hi) with h | ⟨he,_⟩
        · exact h
        · exact (hj (hJ.mpr ⟨tied_prefix_forces_both_marks he,
            tiedState_observe_iff.mpr he⟩)).elim
      rw [and_eq_true]
      constructor
      · cases hf : b.marked false
        · rfl
        · simp [hc₁ (forced false hf)]
      · cases ht : b.marked true
        · rfl
        · simp [hc₂ (forced true ht)]

/-- A literal colored edge set gives a valid local transition at every
cut. Its weight for white closures is the change in the closed blocks
of its white prefix. -/
theorem literal_step {R W : Piece} {n N : ℕ}
    (hR : R ⊆ grid N) (hW : W ⊆ grid N) (hC : Connected R) (hD : ¬ meets R W) :
    let b := observeColors (prefixEdges W n) (prefixEdges R n) (maskAt R n) n
    let b' := observeColors (prefixEdges W (n+1)) (prefixEdges R (n+1)) (maskAt R (n+1)) (n+1)
    ∃ k : Weight,
      step b (maskAt R (n+1)) (choiceAt (R ∪ W) n) = some (b', k) ∧
      (rest (prefixEdges W (n+1)) (n+1,false) (n+1,true)).card =
        (rest (prefixEdges W n) (n,false) (n,true)).card + k.2 := by
  let b := observeColors (prefixEdges W n) (prefixEdges R n) (maskAt R n) n
  let b' := observeColors (prefixEdges W (n+1)) (prefixEdges R (n+1)) (maskAt R (n+1)) (n+1)
  let c := choiceAt (R ∪ W) n
  have h := (step_success_iff b (maskAt R (n+1)) c).mpr
    ⟨mono_literal_choice hD, persists_literal_choice hR hC⟩
  cases he : step b (maskAt R (n+1)) c with
  | none =>
    rw [he] at h
    contradiction
  | some z =>
    obtain ⟨d,k⟩ := z
    have hWhite (i : Bool) (hi : (maskAt R n).has i = true) :
        ¬ usesSite (prefixEdges W n) (n,i) := by
      rintro ⟨e,he,hv⟩
      exact hD ⟨(n,i),maskAt_has.mp hi,⟨e,prefixEdges_subset W n he,hv⟩⟩
    have hRed (i : Bool) : usesSite (prefixEdges R n) (n,i) →
        (maskAt R n).has i = true := by
      rintro ⟨e,he,hv⟩
      exact maskAt_has.mpr ⟨e,prefixEdges_subset R n he,hv⟩
    have hg := colored_append_observe (prefix_subset_grid hW) (prefix_subset_grid hR) hWhite hRed he
    change observeColors ((c.restrict b (maskAt R (n+1)) false).append n (prefixEdges W n))
      ((c.restrict b (maskAt R (n+1)) true).append n (prefixEdges R n))
      (maskAt R (n+1)) (n+1) = d ∧ _ at hg
    have hr := restrict_literal_choice (n := n) hD
    change c.restrict b (maskAt R (n+1)) true = _ ∧ c.restrict b (maskAt R (n+1)) false = _ at hr
    rw [hr.1,hr.2,prefix_append_choice hW,prefix_append_choice hR] at hg
    exact ⟨k,hg.1.symm ▸ he,hg.2⟩

#print axioms literal_step

end LadderMark

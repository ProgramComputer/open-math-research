import TransferSupport

namespace Transfer
variable {K : Type} [CommSemiring K] [LinearOrder K] [IsStrictOrderedRing K]
  [CanonicallyOrderedAdd K]

/-- The same residual row witnesses the two endpoint identities.
The inequalities on that residual are stronger than just bracketing A. -/
def Residual (lo A hi : Row K) : Prop :=
  ∃ d : Row K, A = hi + d ∧ A = lo + shift d ∧ Rel d hi ∧ Rel lo (shift d)

variable {lo A hi : Row K}

omit [IsStrictOrderedRing K] [CanonicallyOrderedAdd K] in
theorem Residual.constant (a : Row K) : Residual a a a := by
  exact ⟨0, by simp, by simp, Rel.zero_left a, by rw [shift_zero]; exact Rel.zero_right a⟩

omit [IsStrictOrderedRing K] [CanonicallyOrderedAdd K] in
theorem Residual.identity (h : Residual lo A hi) : A + shift hi = lo + shift A := by
  obtain ⟨d,hd,he,_,_⟩ := h
  conv_lhs => rw [he, add_assoc, add_comm (shift d), ← shift_add, ← hd]

omit [CanonicallyOrderedAdd K] in
theorem Residual.first (h : Residual lo A hi) : Rel lo A := by
  obtain ⟨d,_,he,_,hr⟩ := h
  rw [he]
  exact (Rel.refl _).add_right hr

omit [CanonicallyOrderedAdd K] in
theorem Residual.last (h : Residual lo A hi) : Rel A hi := by
  obtain ⟨d,hd,_,hr,_⟩ := h
  rw [hd]
  exact (Rel.refl _).add_left hr

def LC (F : Forms K) : Prop := ∀ σ : Color, Rel (coeff F σ) (shift (coeff F σ))
def Endpoints (F : Forms K) : Prop :=
  ∀ (σ : Color) (j : ℕ), σ j = .free →
    Residual (coeff F (pin σ j .low)) (coeff F σ) (coeff F (pin σ j .high))

def Sandwich (F : Forms K) : Prop :=
  ∀ (σ : Color) (L : Form K),
    Rel (coeff F σ) (coeff (L::F) σ) ∧ Rel (coeff (L::F) σ) (shift (coeff F σ))

theorem sandwich {F : Forms K} (hc : LC F) (he : Endpoints F) : Sandwich F := by
  intro σ L
  have h (j : ℕ) :
      Rel (coeff F σ) (act j (coeff F) σ) ∧
      Rel (act j (coeff F) σ) (shift (coeff F σ)) := by
    cases e : σ j with
    | low => rw [act,e]; exact ⟨Rel.refl _,hc σ⟩
    | high => rw [act,e]; exact ⟨hc σ,Rel.refl _⟩
    | free =>
      have r := he σ j e
      rw [act,e]
      constructor
      · apply (Rel.refl _).add_right
        by_cases live : Live (coeff F σ)
        · exact (hc σ).trans r.last.step live.step
        · rw [inactive live σ]; exact Rel.zero_left _
      · rw [r.identity]
        apply Rel.add_left _ (Rel.refl _)
        by_cases live : Live (coeff F σ)
        · exact r.first.trans (hc σ) live
        · rw [inactive live σ,shift_zero]; exact Rel.zero_right _
  induction L with
  | nil => rw [empty_factor]; exact ⟨Rel.zero_right _,Rel.zero_left _⟩
  | cons t l ih =>
    obtain ⟨c,j⟩ := t
    rw [split_term]
    exact ⟨((h j).1.wt_right c).add_right ih.1, ((h j).2.wt_left c).add_left ih.2⟩

theorem lc_cons {F : Forms K} (hs : Sandwich F) (L : Form K) : LC (L::F) := by
  intro σ
  by_cases live : Live (coeff F σ)
  · exact (hs σ L).2.trans (hs σ L).1.step live.step
  · rw [inactive_cons live L]; exact Rel.zero_left _

omit [IsStrictOrderedRing K] in
theorem lc_nil : LC ([] : Forms K) := by
  intro σ i j hij
  simp only [coeff_nil,shift]
  split_ifs <;> first | omega | simp

end Transfer

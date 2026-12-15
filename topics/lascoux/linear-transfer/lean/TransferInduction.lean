import TransferBracket

namespace Transfer
variable {K : Type} [CommSemiring K] [LinearOrder K] [IsStrictOrderedRing K]
  [CanonicallyOrderedAdd K]

/-- Add a single term c x_j to the distinguished factor L.
The old residual grows by exactly c times the product with this factor deleted. -/
theorem insert_mark {F : Forms K} {L : Form K} (hc : LC F)
    (hf : Endpoints F) (hm : Endpoints (L::F))
    (σ : Color) (j : ℕ) (e : σ j = .free) (c : K) :
    Residual (coeff (((c,j)::L)::F) (pin σ j .low)) (coeff (((c,j)::L)::F) σ)
      (coeff (((c,j)::L)::F) (pin σ j .high)) := by
  let lo := pin σ j .low
  let hi := pin σ j .high
  have rf := hf σ j e
  have dl := sandwich hc hf lo L
  have dh := sandwich hc hf hi L
  obtain ⟨d, hu, hv, du, dv⟩ := hm σ j e
  have dead (τ : Color) (h : ¬ Live (coeff (L::F) τ)) : d = 0 := by
    rw [inactive h σ, inactive h (pin σ j .high), zero_add] at hu
    exact hu.symm
  have lf : Rel (coeff F σ) (wt c (shift (coeff F hi)) + coeff (L::F) hi) := by
    by_cases h : Live (coeff F hi)
    · exact rf.last.trans (((hc hi).wt_right c).add_right dh.1) h
    · rw [inactive h σ]; exact Rel.zero_left _
  have ld : Rel d (wt c (shift (coeff F hi)) + coeff (L::F) hi) := by
    by_cases h : Live (coeff (L::F) hi)
    · exact du.trans ((dh.2.wt_right c).add_right (Rel.refl _)) h
    · rw [dead hi h]; exact Rel.zero_left _
  have uf : Rel (wt c (coeff F lo) + coeff (L::F) lo) (shift (coeff F σ)) := by
    by_cases h : Live (coeff F lo)
    · exact (((hc lo).wt_left c).add_left dl.2).trans rf.first.step h.step
    · rw [inactive h σ,shift_zero]; exact Rel.zero_right _
  have ud : Rel (wt c (coeff F lo) + coeff (L::F) lo) (shift d) := by
    by_cases h : Live (coeff (L::F) lo)
    · exact ((dl.1.wt_left c).add_left (Rel.refl _)).trans dv h
    · rw [dead lo h,shift_zero]; exact Rel.zero_right _
  rw [split_term,split_term,split_term]
  have hlow : act j (coeff F) lo = coeff F lo := by simp [act,lo]
  have hhigh : act j (coeff F) hi = shift (coeff F hi) := by simp [act,hi]
  have hfree : act j (coeff F) σ = coeff F σ + shift (coeff F hi) := by simp [act,e,hi]
  rw [hlow,hhigh,hfree]
  refine ⟨wt c (coeff F σ) + d, ?_, ?_, (lf.wt_left c).add_left ld, ?_⟩
  · rw [hu,wt_add]
    dsimp [hi]
    ac_rfl
  · rw [rf.identity,hv,wt_add,shift_add,shift_wt]
    dsimp [lo]
    ac_rfl
  · rw [shift_add, shift_wt]
    exact (uf.wt_right c).add_right ud

theorem transfer (F : Forms K) : LC F ∧ Endpoints F := by
  suffices ∀ n : ℕ, ∀ G : Forms K, cost G = n → LC G ∧ Endpoints G from this _ F rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G eg
    constructor
    · cases G with
      | nil => exact lc_nil
      | cons L F =>
        have h : cost F < n := by simp only [cost] at eg; omega
        have t := ih _ h F rfl
        exact lc_cons (sandwich t.1 t.2) L
    · intro σ j e
      by_cases h : Missing G j
      · rw [missing_pin h,missing_pin h]
        exact Residual.constant _
      obtain ⟨c,L,F,heu,hcost⟩ := expose h
      simp only [cost,List.length_cons] at hcost
      have h1 : cost F < n := by omega
      have h2 : cost (L::F) < n := by rw [cost]; omega
      have t := ih _ h1 F rfl
      rw [heu]
      exact insert_mark t.1 t.2 (ih _ h2 (L::F) rfl).2 σ j e c

theorem coefficient_order : Statement := by
  intro R _ _ _ _ F σ
  obtain ⟨hc,he⟩ := transfer F
  refine ⟨hc σ, sandwich hc he σ, ?_⟩
  intro j e
  have r := he σ j e
  refine ⟨r.first,r.last,?_⟩
  by_cases h : Live (coeff F σ)
  · exact r.first.trans r.last h
  · rw [inactive h (pin σ j .low)]; exact Rel.zero_left _

#print axioms coefficient_order
end Transfer

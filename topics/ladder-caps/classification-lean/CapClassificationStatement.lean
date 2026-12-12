import SixStatement

namespace FiniteLadderCap

open Polynomial

/-- A positive-width row has exactly its width many simple negative roots,
and each root lies strictly between the two adjacent roots of the next row. -/
def AllRows (s : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (r : Fin n → ℝ) (q : Fin (n+1) → ℝ),
      (Six.poly s n).natDegree = n ∧ (Six.poly s (n+1)).natDegree = n+1 ∧
      StrictAnti r ∧ StrictAnti q ∧ (∀ i, r i < 0) ∧ (∀ i, q i < 0) ∧
      (Six.poly s n).roots = (Finset.univ.image r).val ∧
      (Six.poly s (n+1)).roots = (Finset.univ.image q).val ∧
      ∀ i : Fin n, q i.succ < r i ∧ r i < q i.castSucc

/-- The classification and its stronger obstruction for every excluded cap. -/
def Claim : Prop :=
  (∀ s : ℕ, 1 ≤ s → (AllRows s ↔ s ≤ 5)) ∧
  ∀ s : ℕ, 6 ≤ s → ∃ n : ℕ, 1 ≤ n ∧
    ∃ z : ℂ, ((Six.poly s n).map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0

theorem AllRows.splits {s : ℕ} (h : AllRows s) {n : ℕ} (hn : 1 ≤ n) :
    (Six.poly s n).Splits := by
  obtain ⟨r, _, hd, _, hr, _, _, _, hroots, _, _⟩ := h n hn
  rw [splits_iff_card_roots, hd, hroots]
  change (Finset.univ.image r).card = n
  rw [Finset.card_image_of_injective _ hr.injective]
  simp

/-- An all-width classifier follows from the positive rows and a single
nonsplit row at every larger cap. -/
theorem interlacing_iff_of_bounds
    (hpos : ∀ s : ℕ, 1 ≤ s → s ≤ 5 → AllRows s)
    (hneg : ∀ s : ℕ, 6 ≤ s → ∃ n : ℕ, 1 ≤ n ∧ ¬ (Six.poly s n).Splits)
    (s : ℕ) (hs : 1 ≤ s) : AllRows s ↔ s ≤ 5 := by
  refine ⟨?_, hpos s hs⟩
  intro h
  by_contra hn
  obtain ⟨n, hwidth, hbad⟩ := hneg s (by omega)
  exact hbad (h.splits hwidth)

#print axioms interlacing_iff_of_bounds

end FiniteLadderCap

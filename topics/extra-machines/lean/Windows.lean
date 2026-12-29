import Law

/-! Pigeonhole for a finite cover by time windows. Only outer
probabilities are used, so no measurability of the individual starts
or of the event of a particular occupied configuration is needed. -/

noncomputable section
namespace Extra
variable {Ω : Type}

def someBin (B : ℕ → Set Ω) (k : ℕ) := {w | ∃ j < k, w ∈ B j}

lemma priceBins (L : Law Ω) (B : ℕ → Set Ω) (k : ℕ) (u : ℝ)
    (h : ∀ j < k, L.p (B j) ≤ u) :
    L.p (someBin B k) ≤ (k : ℝ) * u := by
  induction k with
  | zero =>
    have e : someBin B 0 = ∅ := by ext; simp [someBin]
    simp [e,L.empty]
  | succ k ih =>
    have a : someBin B (k+1) ⊆ someBin B k ∪ B k := by
      rintro w ⟨j,hj,hw⟩
      by_cases he : j = k
      · exact Or.inr (he ▸ hw)
      exact Or.inl ⟨j,by omega,hw⟩
    have b := ih fun j hj => h j (by omega)
    have c := (L.mono a).trans (L.union _ _)
    push_cast
    linarith [h k (by omega)]

lemma binOf (t s v : ℝ) (ht : t ≤ s) (k : ℕ) (hu : s < t + k * v) :
    ∃ j < k, t + (j : ℝ) * v ≤ s ∧ s < t + ((j : ℝ)+1) * v := by
  induction k with
  | zero => simp only [Nat.cast_zero,zero_mul,add_zero] at hu; exact False.elim (hu.not_ge ht)
  | succ k ih =>
    by_cases h : s < t + (k : ℝ) * v
    · obtain ⟨j,hj,h1,h2⟩ := ih h
      exact ⟨j,by omega,h1,h2⟩
    exact ⟨k, Nat.lt_succ_self _, le_of_not_gt h, by simpa using hu⟩

lemma richBin (L : Law Ω) (i : ℕ) (E D : Set Ω) (B : ℕ → Set Ω)
    (he : dur (size i) ≤ L.p E)
    (hd : L.p D < dur (size i) / 2)
    (cov : E ⊆ D ∪ someBin B (bins i)) :
    ∃ k < bins i, dur (size (i+1)) < L.p (B k) := by
  by_contra hn
  have a := priceBins L B (bins i) (dur (size (i+1)))
    (fun k hk => le_of_not_gt fun hg => hn ⟨k,hk,hg⟩)
  rw [slot_area] at a
  linarith [(he.trans (L.mono cov)).trans (L.union _ _)]

end Extra
end

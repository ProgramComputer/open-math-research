import TransferInduction

namespace Transfer

variable {K : Type} [CommSemiring K]

def labels {R : Type} (F : Forms R) : List ℕ := F.flatMap fun L => L.map Prod.snd

theorem locality (F : Forms K) (σ τ : Color)
    (h : ∀ j ∈ labels F, σ j = τ j) : coeff F σ = coeff F τ := by
  induction F generalizing σ τ with
  | nil => rw [coeff_nil,coeff_nil]
  | cons L F ih =>
    have hf : ∀ j ∈ labels F, σ j = τ j :=
      fun j hj => h j (List.mem_append_right _ hj)
    have hl : ∀ t ∈ L, σ t.2 = τ t.2 := by
      intro t ht
      apply h
      simp only [labels,List.flatMap_cons,List.mem_append]
      exact Or.inl (List.mem_map_of_mem ht)
    clear h
    induction L with
    | nil => simp [empty_factor]
    | cons t l step =>
      obtain ⟨c,k⟩ := t
      have hk : σ k = τ k := hl (c,k) (by simp)
      rw [split_term,split_term,step (fun t ht => hl t (List.mem_cons_of_mem _ ht))]
      have hp : coeff F (pin σ k .high) = coeff F (pin τ k .high) := by
        apply ih
        intro j hj
        simp only [pin,hf j hj]
      simp only [act,hk,ih σ τ hf,hp]

variable [LinearOrder K] [IsStrictOrderedRing K] [CanonicallyOrderedAdd K]

theorem pin_order (F : Forms K) (σ : Color) (j : ℕ) (v : Mode)
    (h : (σ j).rank ≤ v.rank) : Rel (coeff F σ) (coeff F (pin σ j v)) := by
  let ρ := pin σ j .free
  have hh : ρ j = .free := pin_same _ _ _
  obtain ⟨hl,hu,hlh⟩ := (coefficient_order K F ρ).2.2 j hh
  have rep (b : Mode) : pin ρ j b = pin σ j b := by
    funext i; by_cases e : i = j <;> simp [ρ,pin,e]
  rw [rep] at hl
  rw [rep] at hu
  rw [rep,rep] at hlh
  have old : pin σ j (σ j) = σ := by funext k; by_cases e : k = j <;> simp [pin,e]
  cases e : σ j <;> cases v <;> rw [e] at h old <;> simp only [Mode.rank] at h
  · rw [old]; exact Rel.refl _
  · rw [old] at hl; exact hl
  · rw [old] at hlh; exact hlh
  · omega
  · rw [old]; exact Rel.refl _
  · unfold ρ at hu; rw [old] at hu; exact hu
  · omega
  · omega
  · rw [old]; exact Rel.refl _

theorem increase (F : Forms K) (σ τ : Color) (h : Increasing σ τ) :
    Rel (coeff F σ) (coeff F τ) := by
  suffices ∀ l : List ℕ, ∀ s : Color, Increasing s τ →
      (∀ i ∈ labels F, i ∈ l ∨ s i = τ i) → Rel (coeff F s) (coeff F τ) from
    this (labels F) σ h (fun _ hi => Or.inl hi)
  intro l
  induction l with
  | nil =>
    intro s _ hs
    rw [locality F s τ (fun i hi => (hs i hi).resolve_left (by simp))]
    exact Rel.refl _
  | cons j l ih =>
    intro s ht hs
    let r := pin s j (τ j)
    have he : Increasing r τ := by
      intro i
      by_cases e : i = j
      · subst i; simp [r]
      · simpa [r,pin,e] using ht i
    have hf : ∀ i ∈ labels F, i ∈ l ∨ r i = τ i := by
      intro i hi
      by_cases e : i = j
      · subst i; simp [r]
      · simpa [r,pin,e] using hs i hi
    by_cases hr : Live (coeff F r)
    · exact (pin_order F s j _ (ht j)).trans (ih r he hf) hr
    · rw [inactive hr s]; exact Rel.zero_left _

theorem append_order (F G : Forms K) (σ τ : Color) (h : Increasing σ τ) :
    Rel (coeff F σ) (coeff (G ++ F) τ) := by
  induction G with
  | nil => exact increase F σ τ h
  | cons L G ih =>
    have hd := (coefficient_order K (G++F) τ).2.1 L
    by_cases live : Live (coeff (G++F) τ)
    · exact ih.trans hd.1 live
    · rw [List.cons_append,inactive_cons live L]; exact Rel.zero_right _

theorem no_gap {a : Row K} (h : Rel a (shift a)) (i k j : ℤ)
    (hik : i < k) (hkj : k < j) (hi : 0 < a i) (hj : 0 < a j) : 0 < a k := by
  suffices ∀ n : ℕ, ∀ u : ℤ, u = i + (n : ℤ) → u < j → 0 < a u by
    exact this (k-i).toNat k (by omega) hkj
  intro n
  induction n with
  | zero => intro u hu _; simp only [Nat.cast_zero,add_zero] at hu; exact hu.symm ▸ hi
  | succ n ih =>
    intro u hu hlt
    have hp := ih (u-1) (by omega) (by omega)
    have he := (mul_pos hj hp).trans_le (h u j hlt)
    apply lt_of_le_of_ne zero_le
    intro hz
    rw [← hz,zero_mul] at he
    exact lt_irrefl _ he

theorem simultaneous : FullStatement := by
  refine ⟨coefficient_order, ?_⟩
  intro R _ _ _ _ F σ
  have lc := (coefficient_order R F σ).1
  refine ⟨fun τ G h => append_order F G σ τ h, ?_, no_gap lc⟩
  intro i
  have h := lc i (i+1) (by omega)
  simp only [shift,add_sub_cancel_right] at h
  rw [mul_comm,sq]
  exact h

#print axioms simultaneous
end Transfer

import Mathlib.Data.Finset.Prod

namespace CollisionCard

variable {α K : Type*} [LinearOrder α] [DecidableEq K]

theorem filter_eq_diag_of_no_pair (S : Finset α) (f : α → K)
    (h : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f x ≠ f y) :
    ((S ×ˢ S).filter fun z => f z.1 = f z.2) = S.diag := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag]
  constructor
  · rintro ⟨⟨hx, hy⟩, heq⟩
    refine ⟨hx, ?_⟩
    rcases lt_trichotomy x y with hlt | he | hgt
    · exact (h hx hy hlt heq).elim
    · exact he
    · exact (h hy hx hgt heq.symm).elim
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨hx, hx⟩, rfl⟩

theorem filter_eq_diag_union_of_unique_pair (S : Finset α) (f : α → K) {u v : α}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u < v) (hf : f u = f v)
    (h : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f x = f y → x = u ∧ y = v) :
    ((S ×ˢ S).filter fun z => f z.1 = f z.2) =
      S.diag ∪ {(u, v), (v, u)} := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_diag,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, heq⟩
    rcases lt_trichotomy x y with hlt | he | hgt
    · exact Or.inr (Or.inl (h hx hy hlt heq))
    · exact Or.inl ⟨hx, he⟩
    · exact Or.inr (Or.inr (h hy hx hgt heq.symm).symm)
  · rintro (⟨hx, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨hx, hx⟩, rfl⟩
    · exact ⟨⟨hu, hv⟩, hf⟩
    · exact ⟨⟨hv, hu⟩, hf.symm⟩

theorem card_of_no_pair (S : Finset α) (f : α → K)
    (h : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f x ≠ f y) :
    ((S ×ˢ S).filter fun z => f z.1 = f z.2).card = S.card := by
  rw [filter_eq_diag_of_no_pair S f h, Finset.diag, Finset.card_map]

theorem card_of_unique_pair (S : Finset α) (f : α → K) {u v : α}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u < v) (hf : f u = f v)
    (h : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f x = f y → x = u ∧ y = v) :
    ((S ×ˢ S).filter fun z => f z.1 = f z.2).card = S.card + 2 := by
  have hd : Disjoint S.diag ({(u, v), (v, u)} : Finset (α × α)) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hdiag hpair
    have heq := (Finset.mem_diag.mp hdiag).2
    rcases Finset.mem_insert.mp hpair with hxy | hyx
    · cases hxy
      exact (ne_of_lt huv) heq
    · have hxy := Finset.mem_singleton.mp hyx
      cases hxy
      exact (ne_of_lt huv) heq.symm
  rw [filter_eq_diag_union_of_unique_pair S f hu hv huv hf h,
    Finset.card_union_of_disjoint hd, Finset.diag, Finset.card_map, Finset.card_pair]
  exact fun he => ne_of_lt huv (Prod.mk.inj he).1

theorem card_subset_of_unique_pair {S T : Finset α} (hTS : T ⊆ S)
    (f : α → K) {u v : α} (huv : u < v) (hf : f u = f v)
    (h : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x < y → f x = f y → x = u ∧ y = v) :
    ((T ×ˢ T).filter fun z => f z.1 = f z.2).card =
      T.card + if u ∈ T ∧ v ∈ T then 2 else 0 := by
  by_cases hmem : u ∈ T ∧ v ∈ T
  · rw [if_pos hmem]
    exact card_of_unique_pair T f hmem.1 hmem.2 huv hf
      (by
        intro x y hx hy hlt he
        exact h (hTS hx) (hTS hy) hlt he)
  · rw [if_neg hmem, Nat.add_zero]
    apply card_of_no_pair
    intro x y hx hy hlt he
    obtain ⟨rfl, rfl⟩ := h (hTS hx) (hTS hy) hlt he
    exact hmem ⟨hx, hy⟩

end CollisionCard

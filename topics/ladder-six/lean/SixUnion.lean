import SixGraph

namespace Six

theorem Connected.nonempty {a : Piece} (h : Connected a) : a.Nonempty := by
  induction h with
  | one e => exact ⟨e, Finset.mem_singleton_self e⟩
  | join _ _ _ ih _ => exact ih.mono Finset.subset_union_left

theorem mem_edges {e : Edge} {p : Packing} :
    e ∈ edges p ↔ ∃ a ∈ p, e ∈ a := Finset.mem_biUnion

theorem meets_mono {a b c d : Piece} (h : meets a b) (hac : a ⊆ c) (hbd : b ⊆ d) :
    meets c d := by
  obtain ⟨v, ⟨e, he, hve⟩, ⟨f, hf, hvf⟩⟩ := h
  exact ⟨v, ⟨e, hac he, hve⟩, ⟨f, hbd hf, hvf⟩⟩

theorem meets_self {a : Piece} (ha : a.Nonempty) : meets a a := by
  obtain ⟨e, he⟩ := ha
  exact ⟨e.1, ⟨e, he, Or.inl rfl⟩, ⟨e, he, Or.inl rfl⟩⟩

theorem Connected.subset_component {a : Piece} {p : Packing}
    (ha : Connected a) (hp : Valid p) (hs : a ⊆ edges p) : ∃ b ∈ p, a ⊆ b := by
  induction ha with
  | one e =>
    obtain ⟨b, hb, he⟩ := mem_edges.mp (hs (Finset.mem_singleton_self e))
    exact ⟨b, hb, Finset.singleton_subset_iff.mpr he⟩
  | join _ _ hmeet iha ihb =>
    obtain ⟨c, hc, hca⟩ := iha (Finset.subset_union_left.trans hs)
    obtain ⟨d, hd, hdb⟩ := ihb (Finset.subset_union_right.trans hs)
    have hcd := hp.2 c hc d hd (meets_mono hmeet hca hdb)
    subst d
    exact ⟨c, hc, Finset.union_subset hca hdb⟩

theorem valid_unique {p q : Packing} (hp : Valid p) (hq : Valid q)
    (he : edges p = edges q) : p = q := by
  have subset_of_equal {r s : Packing} (hr : Valid r) (hs : Valid s)
      (hrs : edges r = edges s) : r ⊆ s := by
    have hsub {x : Piece} {u : Packing} (hx : x ∈ u) : x ⊆ edges u :=
      fun _ hm => mem_edges.mpr ⟨x, hx, hm⟩
    intro a ha
    obtain ⟨b, hb, hab⟩ := (hr.1 a ha).subset_component hs
      (hrs ▸ hsub ha)
    obtain ⟨c, hc, hbc⟩ := (hs.1 b hb).subset_component hr
      (hrs.symm ▸ hsub hb)
    have hca : a = c := hr.2 a ha c hc
      (meets_mono (meets_self (hr.1 a ha).nonempty) (fun _ h => h) (hab.trans hbc))
    rw [← hca] at hbc
    rwa [Finset.Subset.antisymm hab hbc]
  exact Finset.Subset.antisymm (subset_of_equal hp hq he) (subset_of_equal hq hp he.symm)

private theorem merge_until_valid (n : ℕ) (p : Packing) (hn : p.card = n)
    (hp : ∀ a ∈ p, Connected a) :
    ∃ q : Packing, Valid q ∧ edges q = edges p := by
  classical
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hv : Valid p
    · exact ⟨p, hv, rfl⟩
    have hw : ∃ a ∈ p, ∃ b ∈ p, meets a b ∧ a ≠ b := by
      have hh : ¬ (∀ a ∈ p, ∀ b ∈ p, meets a b → a = b) := fun h => hv ⟨hp, h⟩
      push Not at hh
      obtain ⟨a, ha, b, hb, hab, hne⟩ := hh
      exact ⟨a, ha, b, hb, hab, hne⟩
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hw
    let r := (p.erase a).erase b
    let m := insert (a ∪ b) r
    have hbr : b ∈ p.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
    have hrcard := Finset.card_erase_add_one hbr
    have hpcard := Finset.card_erase_add_one ha
    have hmcard : m.card < n := by
      have h := Finset.card_insert_le (s := r) (a := a ∪ b)
      change r.card + 1 = (p.erase a).card at hrcard
      change m.card ≤ r.card + 1 at h
      omega
    have hm : ∀ c ∈ m, Connected c := by
      intro c hc
      rcases Finset.mem_insert.mp hc with h | h
      · subst c
        exact Connected.join (hp a ha) (hp b hb) hab
      · exact hp c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hem : edges m = edges p := by
      ext e
      constructor
      · intro he
        obtain ⟨c, hc, hce⟩ := mem_edges.mp he
        rcases Finset.mem_insert.mp hc with h | h
        · subst c
          rcases Finset.mem_union.mp hce with he | he
          · exact mem_edges.mpr ⟨a, ha, he⟩
          · exact mem_edges.mpr ⟨b, hb, he⟩
        · exact mem_edges.mpr ⟨c, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h), hce⟩
      · intro he
        obtain ⟨c, hc, hce⟩ := mem_edges.mp he
        by_cases hca : c = a
        · subst c
          exact mem_edges.mpr ⟨a ∪ b, Finset.mem_insert_self _ _, Finset.mem_union_left _ hce⟩
        by_cases hcb : c = b
        · subst c
          exact mem_edges.mpr ⟨a ∪ b, Finset.mem_insert_self _ _, Finset.mem_union_right _ hce⟩
        exact mem_edges.mpr ⟨c, Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, hc⟩⟩), hce⟩
    obtain ⟨q, hq, heq⟩ := ih m.card hmcard m rfl hm
    exact ⟨q, hq, heq.trans hem⟩

theorem decompose (A : Piece) : ∃ p : Packing, Valid p ∧ edges p = A := by
  let p : Packing := A.image (fun e => {e})
  have hp : ∀ b ∈ p, Connected b := by
    intro b hb
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hb
    exact Connected.one e
  obtain ⟨q, hq, heq⟩ := merge_until_valid p.card p rfl hp
  refine ⟨q, hq, heq.trans ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨b, hb, hbe⟩ := mem_edges.mp he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hb
    rwa [Finset.mem_singleton.mp hbe]
  · intro he
    exact mem_edges.mpr ⟨{e}, (show {e} ∈ p from Finset.mem_image.mpr ⟨e, he, rfl⟩),
      Finset.mem_singleton_self e⟩

end Six

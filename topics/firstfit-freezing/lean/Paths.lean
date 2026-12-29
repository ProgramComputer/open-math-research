import BookingClaim

/-! Interpret frozen appointments by shrinking the available neighborhoods.
These neighborhoods can only shrink while an old job is retained. -/
namespace Booking
open Finset

variable {F : Offers} {a b : State} {i s r : ℕ} {S : Finset ℕ} {f : Placement}

lemma Run.feasible (h : Run F a r) : Feasible F a := by
  cases h with
  | empty e => simp [Feasible,e,Set.InjOn]
  | next _ _ ok => exact ok

lemma Path.future (h : Path F a i r s S f) : a.now < s := by
  cases h with
  | start _ p => exact p
  | push _ _ _ _ p _ => exact p

def changes (a : State) (f : Placement) := a.jobs.filter fun j => f j ≠ a.loc j

lemma Path.bound (h : Path F a i r s S f) (hi : i ∉ a.jobs) :
    (changes a f).card ≤ r ∧ (∀ j ∈ changes a f, a.now < a.loc j ∧ a.now < f j) ∧
      a.now < f i := by
  induction h with
  | @start s _ future =>
    have he : changes a (put a.loc i s) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨mem,ne⟩ := mem_filter.mp hj
      have hn : j ≠ i := by rintro rfl; exact hi mem
      exact ne (ite_eq_right hn)
    simp [he,put,future]
  | @push r s S f j t pref old matched _ future _ ih =>
    obtain ⟨cnt,ok,init⟩ := ih
    have incl : changes a (put f j t) ⊆ insert j (changes a f) := by
      intro x hx
      by_cases he : x = j
      · exact mem_insert.mpr (Or.inl he)
      · obtain ⟨ha,hne⟩ := mem_filter.mp hx
        exact mem_insert_of_mem (mem_filter.mpr ⟨ha,by simpa only [put,ite_eq_right he] using hne⟩)
    have hn : i ≠ j := by rintro rfl; exact hi old
    refine ⟨(card_le_card incl).trans ((card_insert_le _ _).trans (Nat.succ_le_succ cnt)),?_,
      by simpa only [put,ite_eq_right hn] using init⟩
    intro x hx
    by_cases he : x = j
    · subst x
      exact ⟨matched.symm ▸ pref.future,by simpa [put] using future⟩
    · have hc := ok x ((mem_insert.mp (incl hx)).resolve_left he)
      simpa only [put,ite_eq_right he] using hc

def available (F : Offers) (a : State) (j : ℕ) : Finset ℕ :=
  if a.loc j ≤ a.now then {a.loc j} else (F j).filter fun t => a.now < t

lemma own (ha : Feasible F a) {j : ℕ} (hj : j ∈ a.jobs) :
    a.loc j ∈ available F a j := by
  unfold available
  split
  · exact mem_singleton_self _
  · exact mem_filter.mpr ⟨ha.2 j hj,by omega⟩

lemma movable {j t : ℕ} (h : a.now < a.loc j) (ht : t ∈ available F a j) :
    t ∈ F j ∧ a.now < t := by
  rw [available,ite_eq_right (by omega : ¬ a.loc j ≤ a.now)] at ht
  exact mem_filter.mp ht

lemma shrink (ht : a.now ≤ b.now) (hb : Feasible F b)
    {j : ℕ} (hj : j ∈ b.jobs)
    (h : b.loc j ≠ a.loc j → a.now < a.loc j ∧ a.now < b.loc j) :
    available F b j ⊆ available F a j := by
  intro s hs
  by_cases e : a.loc j ≤ a.now
  · have same : b.loc j = a.loc j := by
      by_contra he
      exact (not_lt.mpr e) (h he).1
    simpa only [available,same,ite_eq_left e,ite_eq_left (e.trans ht)] using hs
  rw [available,ite_eq_right e,mem_filter]
  rw [available] at hs
  split at hs
  · have es := mem_singleton.mp hs
    rw [es]
    refine ⟨hb.2 j hj,?_⟩
    by_cases eq : b.loc j = a.loc j
    · omega
    · exact (h eq).2
  · exact ⟨(mem_filter.mp hs).1,ht.trans_lt (mem_filter.mp hs).2⟩

lemma moves_eq (same : ∀ j ∈ a.jobs, b.loc j = f j) : moves a b = (changes a f).card := by
  unfold moves changes
  congr 1
  exact filter_congr (fun j hj => by rw [same j hj])

end Booking

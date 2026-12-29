import Hits

noncomputable section
namespace Extra
open Finset
variable {Ω : Type} {m n i : ℕ} {x : Input} {t : ℝ} {A : Ω → Policy m n}

def retained (A : Ω → Policy m n) (x : Input) (i : ℕ) (t u : ℝ) (w : Ω) : Prop :=
  ∃ b : Finset Idx, b ⊆ (stage x i t).jobs ∧ b.card = i + 1 ∧
    ∀ j ∈ b, (A w).run (stop x i n t) j < u ∧
      u + dur (size (i+1)) / 2 ≤
        (A w).run (stop x i n t) j + (stage x i t).len j

lemma retain {k : ℕ} (h : Past i t x) (hk : k < bins i)
    {w : Ω} (hw : w ∈ hit A x i t k) : retained A x i t (endpt i t k) w := by
  obtain ⟨⟨b,hb,hc,hs⟩,j,hj,hlo,hhi⟩ := hw
  obtain ⟨hl,hu⟩ := endBounds (t := t) hk
  obtain ⟨jm,_,jl⟩ := fromNew (x := x) (t := t) hj
  have hjb : j ∉ b := by
    intro e
    have a := (h.names j (hb e)).2
    rw [(mem_block.mp hj).1] at a
    exact Nat.not_succ_le_self _ a
  refine ⟨insert j b, insert_subset jm (fun z hz => (fromOld h (hb hz)).1),
    by rw [card_insert_of_notMem hjb,hc], ?_⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hzb
  · refine ⟨hhi,?_⟩
    rw [jl]
    unfold endpt
    linarith [dur_pos (size_pos (i+1))]
  obtain ⟨a,c⟩ := hs z hzb
  refine ⟨a.trans hl,?_⟩
  rw [(fromOld h (hb hzb)).2.2]
  linarith [shrink i,dur_pos (size_pos i)]
theorem roomLeft (h : Past i t x) (hn : 2 * size (i+1) ≤ n)
    {u : ℝ} {w : Ω} (hw : retained A x i t u w) : i+1 ≤ m := by
  obtain ⟨b,hb,hc,hs⟩ := hw
  rw [← hc]
  apply ((A w).ok _ (legalStop h hn)).2 u b
  · exact fun j hj => (realNames h j (hb hj)).1
  intro j hj
  obtain ⟨a,e⟩ := hs j hj
  refine ⟨a.le,?_⟩
  rw [(realNames (n := n) h j (hb hj)).2.2]
  linarith [dur_pos (size_pos (i+1))]

theorem preserved {u : ℝ} (h : Past i t x) (a : Past (i+1) u (stage x i t))
    (ht : t < u) (hn : 2 * size (i+1) ≤ n) (hn' : 2 * size (i+1+1) ≤ n)
    {w : Ω} (hw : retained A x i t u w) :
    w ∈ occupied A (stage x i t) (i+1) u := by
  obtain ⟨b,hb,hc,hs⟩ := hw
  refine ⟨b,hb,hc,?_⟩
  intro j hj
  have e := (A w).past _ _ (legalStop h hn) (legalStop a hn') u (before h a ht)
    j (realNames h j (hb hj)).1 (hs j hj).1
  rw [e]
  exact hs j hj

end Extra
end

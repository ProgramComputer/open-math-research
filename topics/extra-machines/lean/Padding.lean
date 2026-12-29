import History

noncomputable section
namespace Extra
open Finset
variable {i n : ℕ} {x : Input} {t u : ℝ}

lemma advance (h : Past i t x) (ht : t ≤ u) (hu : u ≤ t + dur (size i) / 8)
    (room : ∃ s, Fits (i+1) (stage x i t) s) :
    Past (i+1) u (stage x i t) := by
  refine ⟨h.time.trans ht, ?_, stepCard h, fun _ hj => stepNames h hj, ?_,
    fun _ => stepMax h, room⟩
  · linarith [h.slack, shrink i, dur_pos (size_pos i)]
  intro j hj
  obtain ⟨a,b,c,d⟩ := stepData h hj
  exact ⟨a, b.trans ht, c, d⟩

lemma realNames (h : Past i t x) (j : Idx) (hj : j ∈ (stage x i t).jobs) :
    j ∈ (stop x i n t).jobs ∧ (stop x i n t).rel j = (stage x i t).rel j ∧
      (stop x i n t).len j = (stage x i t).len j := by
  have ne := (stepNames h hj).1.ne'
  exact ⟨mem_union_left _ hj, by simp [stop,pad,add,ne]⟩

theorem legalStop (h : Past i t x) (hn : 2 * size (i+1) ≤ n) :
    (stop x i n t).legal n := by
  have hs := stepCard h
  have ha : (stage x i t).jobs.card < n := hs.trans_le hn
  have hg : size (i+1) ≤ n := by omega
  have hn0 : 0 < n := (size_pos _).trans_le hg
  have he : 256 = size 1 := by norm_num [size]
  have hu : 256 ≤ n := he.le.trans ((size_mono (Nat.succ_le_succ (Nat.zero_le i))).trans hg)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : Disjoint (stage x i t).jobs (block 0 (n-(stage x i t).jobs.card)) := by
      refine disjoint_left.mpr fun j hj hj' => ?_
      exact (stepNames h hj).1.ne' (mem_block.mp hj').1
    change (_ ∪ _ : Finset Idx).card = n
    rw [card_union_of_disjoint hd, card_block]
    omega
  · intro j hj
    rcases mem_union.mp hj with a | b
    · obtain ⟨_,R,L⟩ := realNames (n := n) h j a
      rw [R,L]
      obtain ⟨r,_,l,v⟩ := stepData h a
      exact ⟨r, (dur_pos (size_pos _)).trans_le l, (dur_le (size_pos _) hg).trans l, v⟩
    · simp only [stop,pad,add,ite_eq_left (mem_block.mp b).1]
      exact ⟨by norm_num, dur_pos hn0, le_rfl, dur_le (by decide) hu⟩
  · refine ⟨(0,0), mem_union_right _ (mem_block.mpr ⟨rfl,Nat.sub_pos_of_lt ha⟩), ?_⟩
    simp [stop,pad,add]
  · obtain ⟨j,hj,e⟩ := stepMax h
    obtain ⟨m,_,l⟩ := realNames (n := n) h j hj
    exact ⟨j,m,l.trans e⟩

end Extra
end

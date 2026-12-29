import Padding

/-! Agreement of stop inputs before a branching time. -/
noncomputable section
namespace Extra
open Finset
variable {i n : ℕ} {x : Input} {t u : ℝ}

lemma fromOld (h : Past i t x) {j : Idx} (hj : j ∈ x.jobs) :
    j ∈ (stage x i t).jobs ∧ (stage x i t).rel j = x.rel j ∧
    (stage x i t).len j = x.len j := by
  have ne := Nat.ne_of_lt (Nat.lt_succ_of_le (h.names j hj).2)
  exact ⟨mem_union_left _ hj, by simp [stage,add,ne]⟩

lemma fromNew {j : Idx} (hj : j ∈ block (i+1) (size (i+1))) :
    j ∈ (stage x i t).jobs ∧ (stage x i t).rel j = t ∧
    (stage x i t).len j = dur (size (i+1)) := by
  exact ⟨mem_union_right _ hj, by simp [stage,add,(mem_block.mp hj).1]⟩

lemma noPad (hu : u < 2) {y : Input} {j : Idx}
    (hj : j ∈ (pad y n).jobs) (hr : (pad y n).rel j < u) : j ∈ y.jobs := by
  rcases mem_union.mp hj with hy | hp
  · exact hy
  rw [show (pad y n).rel j = 2 by simp [pad, add, (mem_block.mp hp).1]] at hr
  exact False.elim (hu.asymm hr)

lemma before (h : Past i t x) (a : Past (i+1) u (stage x i t)) (lt : t < u) :
    (stop x i n t).agrees (stop (stage x i t) (i+1) n u) u := by
  have small : u < 2 := by linarith [a.slack, dur_pos (size_pos (i+1))]
  have eq (j) (hj : j ∈ (stage x i t).jobs) :
      j ∈ (stop (stage x i t) (i+1) n u).jobs ∧
      (stop x i n t).rel j = (stop (stage x i t) (i+1) n u).rel j ∧
      (stop x i n t).len j = (stop (stage x i t) (i+1) n u).len j := by
    obtain ⟨_,r,l⟩ := realNames (n := n) h j hj
    obtain ⟨mj,r',l'⟩ := fromOld a hj
    obtain ⟨m,r'',l''⟩ := realNames (n := n) a j mj
    exact ⟨m,r.trans (r''.trans r').symm,l.trans (l''.trans l').symm⟩
  refine ⟨fun j => ⟨?_,?_⟩,fun j hj hr => (eq j (noPad small hj hr)).2⟩
  · rintro ⟨hj,hr⟩
    obtain ⟨m,e,_⟩ := eq j (noPad small hj hr)
    exact ⟨m, lt_of_eq_of_lt e.symm hr⟩
  · rintro ⟨hj,hr⟩
    have hj' := noPad small hj hr
    rcases mem_union.mp hj' with hold | hnew
    · obtain ⟨m,e,_⟩ := realNames (n := n) h j hold
      exact ⟨m,lt_of_eq_of_lt e ((stepData h hold).2.1.trans_lt lt)⟩
    · have e := (realNames (n := n) a j hj').2.1.trans
        (fromNew (x := stage x i t) (t := u) hnew).2.1
      exact False.elim (hr.ne e)

end Extra
end

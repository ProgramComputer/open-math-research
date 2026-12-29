import Blocks

/-! Before the next release, two padded inputs expose the same prefix.
The label 0 is reserved for the padding block. -/
noncomputable section
namespace Extra
open Finset

variable {i n : ℕ} {x : Input} {t : ℝ}

def blank : Input := ⟨∅, fun _ => 0, fun _ => 0⟩

theorem beginPast : Past 0 0 blank := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [dur, size]
  · simp [blank, size]
  · simp [blank]
  · simp [blank]
  · simp
  · exact ⟨fun _ => 0, by constructor <;> simp [blank]⟩

theorem stepNames (h : Past i t x) {j : Idx} (hj : j ∈ (stage x i t).jobs) :
    0 < j.1 ∧ j.1 ≤ i + 1 := by
  rcases mem_union.mp hj with ha | hb
  · exact ⟨(h.names j ha).1, Nat.le_succ_of_le (h.names j ha).2⟩
  · rw [(mem_block.mp hb).1]
    exact ⟨Nat.succ_pos _, le_rfl⟩

theorem stepCard (h : Past i t x) : (stage x i t).jobs.card < 2 * size (i+1) := by
  have a := h.card
  have b := size_grow i
  have c := card_union_le x.jobs (block (i+1) (size (i+1)))
  rw [card_block] at c
  exact lt_of_le_of_lt c (by omega)

theorem stepData (h : Past i t x) {j : Idx} (hj : j ∈ (stage x i t).jobs) :
    0 ≤ (stage x i t).rel j ∧ (stage x i t).rel j ≤ t ∧
    dur (size (i+1)) ≤ (stage x i t).len j ∧ (stage x i t).len j ≤ dur 256 := by
  rcases mem_union.mp hj with ha | hb
  · have e : j.1 ≠ i+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (h.names j ha).2)
    obtain ⟨a,b,c,d⟩ := h.data j ha
    simp only [stage, add, ite_eq_right e]
    exact ⟨a,b,(dur_le (size_pos i) (size_mono (Nat.le_succ i))).trans c,d⟩
  · simp only [stage, add, ite_eq_left (mem_block.mp hb).1]
    have he : 256 = size 1 := by norm_num [size]
    exact ⟨h.time,le_rfl,le_rfl,dur_le (by decide) (he.le.trans (size_mono (by omega)))⟩

theorem stepMax (h : Past i t x) :
    ∃ j ∈ (stage x i t).jobs, (stage x i t).len j = dur 256 := by
  by_cases e : i = 0
  · subst i
    refine ⟨(1,0), mem_union_right _ (mem_block.mpr ⟨rfl, size_pos _⟩), ?_⟩
    norm_num [stage, add, size]
  obtain ⟨j,hj,hv⟩ := h.longest e
  have he : j.1 ≠ i+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (h.names j hj).2)
  exact ⟨j, mem_union_left _ hj, by simpa only [stage, add, ite_eq_right he] using hv⟩

end Extra
end

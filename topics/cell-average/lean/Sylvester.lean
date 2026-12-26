import Lead

noncomputable section
namespace CellAverage
open Finset

variable {n : ℕ} {q b : Poly}

/-- In a dependence, take the highest nominal degree with a nonzero
coefficient. Homogenize its row multipliers to the top level by a common
power of y. This would give a relation among the top shifts. -/
theorem RegularTop.independent (top : RegularTop n q b) (hn : 0 < n)
    (dq : Degree n q) (db : Degree (n+1) b) : Independent (constraints n) (rows q b) := by
  classical
  intro a dep z hz
  by_contra hne
  let active := (constraints n).filter fun i => a i ≠ 0
  have hz' : z ∈ active := mem_filter.mpr ⟨hz,hne⟩
  obtain ⟨w,hw,up⟩ := exists_max_image active (level n) ⟨z,hz'⟩
  let s := active.filter fun i => level n i = level n w
  have hw' : w ∈ s := mem_filter.mpr ⟨hw,rfl⟩
  have hs (i) (hi : i ∈ s) : i ∈ constraints n :=
    (mem_filter.mp (mem_filter.mp hi).1).1
  have hlevel (i) (hi : i ∈ s) : level n i = level n w := (mem_filter.mp hi).2
  have dep' (v : ℕ → ℝ) : ∑ i ∈ s, a i * topRows q b n (position i) v = 0 := by
    have h := dep (scan (level n w) v)
    rw [← h, ← sum_subset hs]
    · apply sum_congr rfl
      intro i hi
      rw [← hlevel i hi,scan_level]
    intro i hi ho
    by_cases hz0 : a i = 0
    · rw [hz0,zero_mul]
    have act : i ∈ active := mem_filter.mpr ⟨hi,hz0⟩
    have lt : level n i < level n w := lt_of_le_of_ne (up i act)
      (fun he => ho (mem_filter.mpr ⟨act,he⟩))
    rw [(row_level dq db i).vanish _ (by
      intro j k h
      exact ite_eq_right (by omega : j+k ≠ level n w)),mul_zero]
  let f (m : ℕ ⊕ ℕ) := ∑ i ∈ s, if position i = m then a i else 0
  have rel (v) : ∑ m ∈ positions n, f m * topRows q b n m v = 0 := by
    simp only [f,sum_mul]
    rw [sum_comm]
    refine Eq.trans ?_ (dep' v)
    apply sum_congr rfl
    intro i hi
    rw [sum_eq_single_of_mem (position i) (position_mem hn (hs i hi)),ite_eq_left rfl]
    intro j _ ne
    rw [ite_eq_right (Ne.symm ne),zero_mul]
  have eq := top f rel (position w) (position_mem hn (hs _ hw'))
  unfold f at eq
  rw [sum_eq_single_of_mem w hw',ite_eq_left rfl] at eq
  · exact (mem_filter.mp hw).2 eq
  intro i hi ne
  exact ite_eq_right (fun e => ne (level_inj (hlevel i hi) e))

end CellAverage

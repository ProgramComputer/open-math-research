import Counts

open Finset
namespace Alloc

private theorem feasible : valid (equal 29) := by
  constructor
  · intro i _
    unfold equal
    split <;> norm_num
  · rw [mass, inter_eq_right.mpr (range_mono (by decide)), card_range]
    norm_num

private theorem omitted : ¬ (published 29 ∨ earlier 29) := by
  norm_num [published, earlier, below, d]

private theorem finite_gap {s : ℕ} (hs : s ≤ 37) (hne : s ≠ 29) :
    total s < total 29 := by
  have h : (List.range 38).all (fun i => decide (i = 29 ∨ total i ≤ 1418592)) = true := by
    decide +kernel
  have w : total 29 = 1425060 := by decide +kernel
  have h' := of_decide_eq_true (List.all_eq_true.mp h s (List.mem_range.mpr (by omega)))
  omega

/-- Neither list contains an optimal allocation at these parameters. -/
theorem resolution : Claim := by
  refine ⟨by norm_num [d], by norm_num [d], ?_⟩
  rintro ⟨s,hp,hs,hl,ho⟩
  have hne : s ≠ 29 := fun he => omitted (he ▸ hl)
  have h := ho.2 _ feasible
  rw [count (by decide : 1 ≤ 29) (by decide), count hp hs] at h
  exact (finite_gap hs hne).not_ge h

end Alloc

#print axioms Alloc.resolution

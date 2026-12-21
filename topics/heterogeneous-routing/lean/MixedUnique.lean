import MixedBase

/-!
# Aggregate loads at fixed demands

Compare two profiles satisfying the unilateral marginal conditions. If every
user's demand weakly increases, each link's aggregate load weakly increases.
Applying this in both directions gives uniqueness for a fixed demand vector.
-/

namespace Mixed

open Finset

variable {k n : ℕ} {f g : Fin n → ℝ → ℝ} {X Y : Fin k → Fin n → ℝ}

private theorem load_le_of_demand_le
    (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j) (hy : ∀ u j, 0 ≤ Y u j)
    (mx : Marginal f g X) (my' : Marginal f g Y)
    (he : ∀ u, (∑ j, X u j) ≤ ∑ j, Y u j) (a : Fin n) :
    load X a ≤ load Y a := by
  by_contra! ha
  -- Some user sends more at X over the set of links whose total load falls.
  let S := univ.filter (fun i => load Y i < load X i)
  have hs : S.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩
  have hS : (∑ i ∈ S, load Y i) < ∑ i ∈ S, load X i :=
    sum_lt_sum_of_nonempty hs fun _ hi => (mem_filter.mp hi).2
  unfold load at hS
  rw [sum_comm, sum_comm (s := S)] at hS
  obtain ⟨u, _, hu⟩ := exists_lt_of_sum_lt hS
  obtain ⟨i, hi, hxi⟩ := exists_lt_of_sum_lt hu
  -- That user must compensate by sending more at Y on a link outside S.
  let T := univ.filter (fun j => ¬load Y j < load X j)
  have hu' : (∑ j ∈ T, X u j) < ∑ j ∈ T, Y u j := by
    by_contra! h
    have hbad := add_lt_add_of_lt_of_le hu h
    unfold S T at hbad
    rw [sum_filter_add_sum_filter_not, sum_filter_add_sum_filter_not] at hbad
    exact (he u).not_gt hbad
  obtain ⟨j, hj, hyj⟩ := exists_lt_of_sum_lt hu'
  have hi' : load Y i < load X i := (mem_filter.mp hi).2
  have hj' : load X j ≤ load Y j := le_of_not_gt (mem_filter.mp hj).2
  have nx (b : Fin n) : 0 ≤ load X b := sum_nonneg fun u _ => hx u b
  have ny (b : Fin n) : 0 ≤ load Y b := sum_nonneg fun u _ => hy u b
  -- The marginal cost strictly falls on i and weakly rises on j.
  have hiCost : mc f g Y u i < mc f g X u i :=
    add_lt_add_of_lt_of_le (hf.inc i (ny i) (nx i) hi')
      (mul_le_mul hxi.le (hf.mono i (ny i) hi'.le) (hf.slope i (ny i)) (hx u i))
  have hjCost : mc f g X u j ≤ mc f g Y u j :=
    add_le_add ((hf.inc j).monotoneOn (nx j) (ny j) hj')
      (mul_le_mul hyj.le (hf.mono j (nx j) hj') (hf.slope j (nx j)) (hy u j))
  exact hiCost.not_ge ((mx u i j ((hy u i).trans_lt hxi)).trans
    (hjCost.trans (my' u j i ((hx u j).trans_lt hyj))))

/-- Two marginal equilibria for the same user demands give identical link loads. -/
theorem unique_load
    (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j) (hy : ∀ u j, 0 ≤ Y u j)
    (mx : Marginal f g X) (my' : Marginal f g Y)
    (he : ∀ u, (∑ j, X u j) = ∑ j, Y u j) : load X = load Y := by
  funext j
  exact le_antisymm
    (load_le_of_demand_le hf hx hy mx my' (fun u => (he u).le) j)
    (load_le_of_demand_le hf hy hx my' mx (fun u => (he u).ge) j)

end Mixed

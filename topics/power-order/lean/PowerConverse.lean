import PowerQuestion
import Mathlib.Data.List.Permutation

namespace PowerOrder

private lemma cost_nonneg (p : ℝ) {t : ℝ} (ht : 0 ≤ t) (L : List Job) :
    0 ≤ cost p t L := by
  induction L generalizing t with
  | nil => exact le_rfl
  | cons k L ih =>
    have ht' := add_nonneg ht k.pos.le
    exact add_nonneg (mul_nonneg k.nonneg (Real.rpow_nonneg ht' p)) (ih ht')

/-- A scheduled job contributes at least what it would cost at the front. -/
private lemma cost_of_mem {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t)
    {k : Job} {L : List Job} (hk : k ∈ L) :
    k.weight * (t + k.time) ^ p ≤ cost p t L := by
  induction L generalizing t with
  | nil => simp at hk
  | cons x L ih =>
    have ht' := add_nonneg ht x.pos.le
    rw [cost]
    rcases List.mem_cons.mp hk with rfl | h
    · exact le_add_of_nonneg_right (cost_nonneg p ht' L)
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg x.nonneg (Real.rpow_nonneg ht' p)))
      refine le_trans ?_ (ih ht' h)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (add_nonneg ht k.pos.le)
          (add_le_add_left (le_add_of_nonneg_right x.pos.le) _) hp.le) k.nonneg

private lemma pair_improvement {p t : ℝ} {i j : Job} {L : List Job}
    (hL : L.Perm [j, i]) (hcost : cost p t L < cost p t [j, i]) :
    cost p t [i, j] < cost p t [j, i] := by
  rcases List.perm_pair.mp hL with rfl | rfl
  · exact (lt_irrefl _ hcost).elim
  · exact hcost

/-- For any requested positive start time, add a first job of exactly that duration.
Its weight makes the smallest possible delay cost as much as the whole remaining
schedule, so a strictly cheaper permutation must still put it first. -/
theorem necessary {p : ℝ} (hp : 0 < p) (i j : Job) (hg : Global p i j) : Local p i j := by
  intro t ht
  rcases ht.eq_or_lt with rfl | ht'
  · obtain ⟨S, hS, hc⟩ := hg [] [] []
    exact pair_improvement hS hc
  let m := min i.time j.time
  have hm : 0 < m := lt_min i.pos j.pos
  let d := (m + t) ^ p - t ^ p
  have hd : 0 < d :=
    sub_pos.mpr (Real.rpow_lt_rpow ht (lt_add_of_pos_left t hm) hp)
  let k : Job := ⟨t, cost p t [j, i] / d, ht', div_nonneg (cost_nonneg p ht _) hd.le⟩
  have budget : cost p 0 [k, j, i] = k.weight * (m + k.time) ^ p := by
    have hw : k.weight * ((m + t) ^ p - t ^ p) = cost p t [j, i] :=
      div_mul_cancel₀ _ hd.ne'
    rw [mul_sub] at hw
    rw [cost, zero_add]
    exact (sub_eq_iff_eq_add'.mp hw).symm
  obtain ⟨S, hS, hc⟩ := hg [k] [] []
  change S.Perm [k, j, i] at hS
  change cost p 0 S < cost p 0 [k, j, i] at hc
  cases S with
  | nil => simp at hS
  | cons x L =>
    by_cases hx : x = k
    · subst x
      simp only [cost, zero_add, add_lt_add_iff_left] at hc
      exact pair_improvement hS.cons_inv hc
    have hxmem := hS.subset List.mem_cons_self
    have hk := hS.symm.subset List.mem_cons_self
    simp only [List.mem_cons, List.not_mem_nil, or_false, hx, false_or] at hxmem
    have hm' : m ≤ x.time := by
      rcases hxmem with rfl | rfl
      · exact min_le_right _ _
      · exact min_le_left _ _
    have hk' : k ∈ L := (List.mem_cons.mp hk).resolve_left (Ne.symm hx)
    exfalso
    apply hc.not_ge
    rw [budget, cost, zero_add]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg x.nonneg (Real.rpow_nonneg x.pos.le p)))
    refine le_trans ?_ (cost_of_mem hp x.pos.le hk')
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (add_nonneg hm.le k.pos.le) (add_le_add_left hm' _) hp.le) k.nonneg

end PowerOrder

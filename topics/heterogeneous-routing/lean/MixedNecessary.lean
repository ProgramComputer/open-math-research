import MixedBand

/-!
# Necessary conditions on demand splits attaining the balanced loads

The ordering by link prices is common to all users. Where the average
marginal costs agree, this forces agreement for each individual user.
-/

open Finset
namespace Mixed

variable {k n : ℕ} {f g : Fin n → ℝ → ℝ} {X : Fin k → Fin n → ℝ}
  {y : Fin n → ℝ} {T : ℝ}

private lemma mc_of_avg_le (hk : 1 ≤ k) (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j)
    (hm : Marginal f g X) {i j : Fin n}
    (h : avg k f g i (load X i) ≤ avg k f g j (load X j)) (u : Fin k) :
    mc f g X u i ≤ mc f g X u j := by
  rcases le_total (f i (load X i)) (f j (load X j)) with hp | hp
  · exact mc_order hf hx hm hp u
  by_contra! hlt
  have hsum : (∑ a, mc f g X a j) < ∑ a, mc f g X a i :=
    sum_lt_sum (fun a _ => mc_order hf hx hm hp a) ⟨u, mem_univ u, hlt⟩
  rw [mc_sum hk, mc_sum hk] at hsum
  exact hsum.not_ge (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

private lemma no_flow_on_unused (hx : ∀ u j, 0 ≤ X u j) (hload : load X = y)
    (u : Fin k) {j : Fin n} (hj : y j = 0) : X u j = 0 := by
  apply le_antisymm _ (hx u j)
  calc
    _ ≤ load X j := single_le_sum (f := fun a => X a j) (fun a _ => hx a j) (mem_univ u)
    _ = 0 := by rw [hload, hj]

/-- At the balanced loads each user's demand must satisfy both bounds.
No positive demand assumption on that user is needed. -/
theorem necessary (hk : 1 ≤ k) (hf : Regular f g) (ht : 0 < T)
    (hyt : (∑ i, y i) = T) (hb : Balanced k f g y) (hx : ∀ u j, 0 ≤ X u j)
    (hm : Marginal f g X) (he : load X = y) (u : Fin k) :
    Band k T f g y (∑ j, X u j) := by
  have hy (i : Fin n) : 0 ≤ y i := he ▸ load_nn hx i
  have ht' : 0 < ∑ j, y j := by rwa [hyt]
  obtain ⟨a, ha⟩ : ∃ a, 0 < y a := by
    by_contra! h
    exact ht'.not_ge (sum_nonpos fun j _ => h j)
  have hmc (i j : Fin n) (hi : 0 < y i) : mc f g X u i ≤ mc f g X u j := by
    apply mc_of_avg_le hk hf hx hm _ u
    rw [he]
    exact hb i j hi
  -- Subtract the common average from this user's common marginal.
  let s := mc f g X u a - avg k f g a (y a)
  have hs (i : Fin n) (hi : 0 < y i) : avg k f g i (y i) + s = mc f g X u i := by
    have hm' := le_antisymm (hmc i a hi) (hmc a i ha)
    have hb' := le_antisymm (hb i a hi) (hb a i ha)
    rw [hm', hb']
    exact add_sub_cancel _ _
  have share (i : Fin n) : X u i = y i / k + s * invSlope g y i := by
    rcases (hy i).eq_or_lt with hz | hi
    · rw [no_flow_on_unused hx he u hz.symm, invSlope, ← hz]
      simp
    have h := hs i hi
    unfold avg mc at h
    rw [he] at h
    rw [invSlope, ite_eq_left hi, ← div_eq_mul_inv, ← sub_eq_iff_eq_add']
    apply (eq_div_iff (hf.slope_pos i hi).ne').mpr
    rw [sub_mul]
    linarith only [h]
  -- Summing fixes the offset in terms of the user's total demand.
  have hsum : (∑ j, X u j) = T / k + s * ∑ j, invSlope g y j := by
    rw [sum_congr rfl (fun i _ => share i), sum_add_distrib, ← mul_sum]
    simp only [div_eq_mul_inv, ← sum_mul, hyt]
  have hshift : shift k T g y (∑ j, X u j) = s := by
    apply (div_eq_iff (inv_sum_pos hf hy ht').ne').mpr
    rw [hsum, add_sub_cancel_left]
  unfold Band
  rw [hshift]
  refine ⟨fun i => (share i) ▸ hx u i, ?_⟩
  intro i j hi hj
  rw [hs i hi]
  have h := hmc i j hi
  simpa only [mc, no_flow_on_unused hx he u hj, zero_mul, add_zero, he, hj] using h

end Mixed

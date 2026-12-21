import MixedBand

/-!
# Constructing an equilibrium with prescribed aggregate loads

Distribute each demand's excess over the mean among the used links,
proportionally to the reciprocals of their slopes. The user shifts sum to
zero, and each shift adds the same amount to all that user's marginal costs
on used links. The interval conditions ensure feasibility and control entry
into unused links.
-/

namespace Mixed
open Finset

theorem sufficient {k n : ℕ} {f g : Fin n → ℝ → ℝ} {y : Fin n → ℝ} {T : ℝ}
    (hk : 1 ≤ k) (hf : Regular f g) (ht : 0 < T) (hy : ∀ i, 0 ≤ y i)
    (hyt : (∑ i, y i) = T) (hb : Balanced k f g y) (d : Fin k → ℝ)
    (hd : (∑ u, d u) = T) (hdm : ∀ u, Band k T f g y (d u)) :
    ∃ X : Fin k → Fin n → ℝ, (∀ u i, 0 ≤ X u i) ∧ (∀ u, (∑ i, X u i) = d u) ∧
      Marginal f g X ∧ load X = y := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hinv := inv_sum_pos hf hy (hyt.symm ▸ ht)
  let X : Fin k → Fin n → ℝ := fun u i =>
    y i / k + shift k T g y (d u) * invSlope g y i
  have hdiv {m : ℕ} (z : Fin m → ℝ) (a : ℝ) :
      (∑ i, z i / a) = (∑ i, z i) / a := by simp only [div_eq_mul_inv, sum_mul]
  have hsum (u : Fin k) : (∑ i, X u i) = d u := by
    unfold X
    rw [sum_add_distrib, hdiv, hyt, ← mul_sum, shift, div_mul_cancel₀ _ hinv.ne']
    ring
  have hshift : (∑ u, shift k T g y (d u)) = 0 := by
    unfold shift
    rw [hdiv, sum_sub_distrib, hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hk'.ne', sub_self, zero_div]
  have hload : load X = y := by
    funext i
    unfold load X
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hk'.ne', ← sum_mul, hshift, zero_mul, add_zero]
  refine ⟨X, fun u => (hdm u).1, hsum, ?_, hload⟩
  intro u i j hi
  have hzero (l : Fin n) (hl : y l = 0) : X u l = 0 := by
    simp [X, invSlope, hl]
  have hused : 0 < y i := (hy i).lt_of_ne fun h => hi.ne' (hzero i h.symm)
  have hmc (l : Fin n) (hl : 0 < y l) :
      mc f g X u l = avg k f g l (y l) + shift k T g y (d u) := by
    rw [mc, hload, avg]
    unfold X
    rw [invSlope, ite_eq_left hl, add_mul, mul_assoc, inv_mul_cancel₀ (hf.slope_pos l hl).ne',
      mul_one, add_assoc]
  rw [hmc i hused]
  rcases (hy j).eq_or_lt with hj | hj
  · rw [mc, hload, hzero j hj.symm, ← hj, zero_mul, add_zero]
    exact (hdm u).2 i j hused hj.symm
  · rw [hmc j hj]
    exact add_le_add_left (hb i j hused) _

end Mixed

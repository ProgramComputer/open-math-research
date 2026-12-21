import MixedQuestion
import MixedBase
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marginal costs and feasible deviations

A unilateral transfer gives the marginal condition, including on links at zero
load. Conversely the supporting line of each latency gives a lower bound on
the user's cost change under an arbitrary feasible deviation.
-/

namespace Mixed
open Filter Set
open scoped Topology

variable {k n : ℕ} {f g : Fin n → ℝ → ℝ} {X : Fin k → Fin n → ℝ}

private theorem right_minimum {a b : ℝ} {F : ℝ → ℝ} (ha : 0 < a)
    (hd : HasDerivWithinAt F b (Icc 0 a) 0) (hm : ∀ t ∈ Icc 0 a, F 0 ≤ F t) :
    0 ≤ b := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Icc_sdiff_left] at hd
  have : NeBot (𝓝[Ioc 0 a] 0) := by rw [nhdsWithin_Ioc_eq_nhdsGT ha]; infer_instance
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hm t ⟨ht.1.le, ht.2⟩)) ht.1.le

private theorem other_users_nonneg (hx : ∀ u j, 0 ≤ X u j) (u : Fin k) (j : Fin n) :
    0 ≤ load X j - X u j := by
  apply sub_nonneg.mpr
  exact Finset.single_le_sum (f := fun w => X w j) (fun w _ => hx w j) (Finset.mem_univ u)

private theorem deviation_derivative (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j)
    (u : Fin k) (d : Fin n → ℝ) (a : ℝ)
    (hz : ∀ t ∈ Icc 0 a, ∀ j, 0 ≤ X u j + t * d j) :
    HasDerivWithinAt
      (fun t => deviation f X u (fun j => X u j + t * d j))
      (∑ j, d j * mc f g X u j) (Icc 0 a) 0 := by
  unfold deviation
  apply HasDerivWithinAt.fun_sum
  intro j _
  let Z : ℝ → ℝ := fun t => X u j + t * d j
  let Y : ℝ → ℝ := fun t => load X j - X u j + Z t
  have hZ : HasDerivWithinAt Z (d j) (Icc 0 a) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (d j)).const_add (X u j)).hasDerivWithinAt
  have hY : HasDerivWithinAt Y (d j) (Icc 0 a) 0 :=
    hZ.const_add (load X j - X u j)
  have hmap : MapsTo Y (Icc 0 a) (Ici 0) := fun t ht =>
    add_nonneg (other_users_nonneg hx u j) (hz t ht j)
  have hY0 : Y 0 = load X j := by simp [Y, Z]
  have hnon : 0 ≤ Y 0 := by rw [hY0]; exact Finset.sum_nonneg (fun w _ => hx w j)
  have hh := hZ.fun_mul ((hf.deriv j (Y 0) hnon).comp 0 hY hmap)
  have heq : d j * mc f g X u j = d j * (f j ∘ Y) 0 + Z 0 * (g j (Y 0) * d j) := by
    simp only [mc, Function.comp_apply, hY0, show Z 0 = X u j by simp [Z]]
    ring
  rw [heq]
  exact hh

private theorem marginal_of_nash (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j)
    (hN : Nash f X) : Marginal f g X := by
  intro u i j hi
  let d : Fin n → ℝ := fun l => (if l = j then 1 else 0) - (if l = i then 1 else 0)
  have hsum : ∑ l, d l = 0 := by simp [d, Finset.sum_sub_distrib]
  have hnon : ∀ t ∈ Icc 0 (X u i), ∀ l, 0 ≤ X u l + t * d l := by
    intro t ht l
    have ht0 := ht.1
    have hti := ht.2
    have hl := hx u l
    by_cases hli : l = i
    · subst l
      simp only [d, ite_true]
      split <;> linarith
    · simp only [d, ite_eq_right hli]
      split <;> linarith
  have hdir := right_minimum hi (deviation_derivative hf hx u d (X u i) hnon)
    (by
      intro t ht
      have heq : (∑ l, (X u l + t * d l)) = ∑ l, X u l := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
      simpa only [zero_mul, add_zero] using hN u _ (hnon t ht) heq)
  simpa [d, sub_mul, ite_mul, Finset.sum_sub_distrib] using hdir

/-- The term beyond the supporting line is at least the slope times
the squared change in the user's flow. -/
private theorem link_support (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j)
    (u : Fin k) (j : Fin n) (z : ℝ) (hz : 0 ≤ z) :
    X u j * f j (load X j) + (z - X u j) * mc f g X u j ≤
      z * f j (load X j - X u j + z) := by
  have hload : 0 ≤ load X j := Finset.sum_nonneg (fun w _ => hx w j)
  have hnew := add_nonneg (other_users_nonneg hx u j) hz
  unfold mc
  linarith only [mul_le_mul_of_nonneg_left (hf.support j hload hnew) hz,
    mul_nonneg (sq_nonneg (z - X u j)) (hf.slope j hload)]

private theorem nash_of_marginal (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j)
    (hm : Marginal f g X) : Nash f X := by
  intro u z hz hsum
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => simp [deviation]
  | inr h =>
    obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (mc f g X u)
      Finset.univ_nonempty
    have hlink (j : Fin n) :
        X u j * f j (load X j) + (z j - X u j) * mc f g X u i ≤
          z j * f j (load X j - X u j + z j) := by
      apply le_trans _ (link_support hf hx u j (z j) (hz j))
      apply add_le_add_right
      have hij := hmin j (Finset.mem_univ j)
      rcases (hx u j).eq_or_lt with hzero | hpos
      · exact mul_le_mul_of_nonneg_left hij (by rw [← hzero, sub_zero]; exact hz j)
      · rw [hij.antisymm (hm u j i hpos)]
    have htotal := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hlink j)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum,
      sub_self, zero_mul, add_zero] at htotal
    simpa only [deviation, sub_add_cancel] using htotal

theorem nash_iff (hf : Regular f g) (hx : ∀ u j, 0 ≤ X u j) :
    Nash f X ↔ Marginal f g X :=
  ⟨marginal_of_nash hf hx, nash_of_marginal hf hx⟩

end Mixed

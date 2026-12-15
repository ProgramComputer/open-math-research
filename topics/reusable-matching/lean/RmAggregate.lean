import RmAggregateBase
import RmThreshold

noncomputable section
namespace Reuse.Profile
open scoped Classical

variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]
    {D : RankKit R} {c : V → ℝ} {z : V → T → ℝ} {A : (V → R) → V → T → ℝ}

private theorem ag_price_value (D : RankKit R) (c : V → ℝ) (A : (V → R) → V → T → ℝ) :
    D.agPay A (D.price c) = D.W c A - D.eps * D.X c A := by
  have eq : D.price c = fun r v => c v - D.eps * D.bonus c r v := by
    funext r v
    unfold RankKit.price RankKit.bonus
    ring
  rw [eq, D.agPay_sub A (fun _ => c) (fun r v => D.eps * D.bonus c r v),
    D.agPay_const, D.agPay_mul A D.eps (D.bonus c)]
  rfl

variable (H : Profile D c z A)
include H

private theorem ag_price_bound :
    D.L c z A - D.agCap c z A (D.price c) ≤ D.eps * reward c z := by
  simp only [RankKit.L, RankKit.agCap, reward, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun t _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (H.price_bound u t) (H.zn u t)]

/-- Retain a fraction 2εK of each assignment's reward before charging its price.
The remaining weights are nonnegative, so the charge is bounded by their total. -/
theorem expenditure :
    D.eps * (D.X c A + 2 * D.K * D.B c z A) ≤
      D.W c A - D.L c z A + D.eps * reward c z := by
  let b := D.eps * (2 * D.K)
  have nonneg (r : V → R) (v : V) : 0 ≤ D.price c r v - b * c v := by
    have hb : b ≤ 1/2 := by unfold b; linarith only [D.epsK]
    linarith only [D.pr_ge c (H.cn v) r, mul_le_mul_of_nonneg_right hb (H.cn v)]
  have charged := H.ag_cap_le _ nonneg
  rw [D.agCap_sub c z A (D.price c) (fun _ v => b * c v), D.agCap_mul c z A b (fun _ => c),
      D.agPay_sub A (D.price c) (fun _ v => b * c v), D.agPay_mul A b (fun _ => c),
      D.agPay_const, ag_price_value] at charged
  change D.agCap c z A (D.price c) - b * D.C c z A ≤ _ at charged
  unfold RankKit.B
  unfold b at charged
  linarith only [charged, H.ag_price_bound]

private theorem ag_rare_bound :
    D.eps * (D.L c z A - 3 * D.P c z A - D.agCap c z A (D.lo c)) ≤
      D.C c z A - D.L c z A + (D.eps / 100) * reward c z := by
  simp only [RankKit.L, RankKit.agCap, RankKit.C, RankKit.P, reward, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun t _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (H.rare_bound u t) (H.zn u t)]

/-- Count only assignments with a positive discount. Their expected available
benchmark weight starts at 95% of the total before predecessor losses. -/
private theorem ag_positive_scan :
    95/100 * reward c z - D.L c z A ≤ D.W c A - D.agPay A (D.lo c) := by
  have nn (r : V → R) (v : V) : 0 ≤ c v - D.lo c r v :=
    sub_nonneg.mpr (mul_le_of_le_one_right (H.cn v) (D.zerole _))
  have ub (r : V → R) (v : V) : c v - D.lo c r v ≤ c v :=
    sub_le_self _ (mul_nonneg (H.cn v) (D.zeronn _))
  have scan := H.ag_scan _ nn ub
  rw [D.agPay_sub A (fun _ => c) (D.lo c), D.agPay_const] at scan
  refine le_trans (sub_le_sub ?_ le_rfl) scan
  simp only [reward, Finset.mul_sum, D.av_sub, D.av_const, RankKit.lo, D.av_mul, D.av_zeroRank]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun t _ => ?_
  exact le_of_eq (by ring)

/-- Combine the rare-gap estimate with the scan charging only positive discounts. -/
theorem selected :
    D.eps * (94/100 * reward c z - D.W c A - 3 * D.P c z A) ≤ D.W c A - D.L c z A := by
  have low := H.ag_cap_le (D.lo c) (fun _ v => mul_nonneg (H.cn v) (D.zeronn _))
  have low_le : D.agCap c z A (D.lo c) ≤ D.W c A + D.L c z A - 95/100 * reward c z := by
    linarith only [low, H.ag_positive_scan]
  linarith only [H.ag_rare_bound, mul_le_mul_of_nonneg_left low_le D.eps_pos.le, H.ag_C_le]

end Reuse.Profile

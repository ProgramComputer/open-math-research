import RmCharge

noncomputable section
namespace Reuse
open scoped Classical
variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]
variable {D : RankKit R} {c : V → ℝ} {z : V → T → ℝ} {A : (V → R) → V → T → ℝ}

namespace RankKit
variable (D : RankKit R) (c : V → ℝ) (z : V → T → ℝ) (A : (V → R) → V → T → ℝ)

def share (r : V → R) (v : V) (t : T) : ℝ :=
  ∑ u, z u t * (D.zeroRank (r u) * D.part c A u t v)

def credit (u : V) (t : T) (v : V) : ℝ :=
  D.av (fun r => (D.zeroRank (r u) * D.part c A u t v) *
    (D.bonus c r v * D.alive c A r v t))

theorem share_identity :
    (∑ u, ∑ t, z u t * ∑ v, D.credit c A u t v) =
    D.av (fun r => ∑ t, ∑ v, D.share c z A r v t * (D.bonus c r v * D.alive c A r v t)) := by
  unfold share credit
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc, av_sum, av_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro t
  rw [Finset.sum_comm]
end RankKit
namespace Profile
variable (H : Profile D c z A)
include H

theorem share_nn (r : V → R) (v : V) (t : T) : 0 ≤ D.share c z A r v t :=
  Finset.sum_nonneg fun u _ => mul_nonneg (H.zn u t)
    (mul_nonneg (D.zeronn _) (H.part_nn _ _ _))

theorem share_le (r : V → R) (v : V) (t : T) :
    D.share c z A r v t ≤ D.av (fun s => A s v t) := by
  have h := D.av_nonneg (fun s => H.an s v t)
  refine le_trans ?_ (mul_le_of_le_one_left h (H.zsum t))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (H.zn u t)
  exact (mul_le_of_le_one_left (H.part_nn u t v) (D.zerole (r u))).trans
    (D.av_mono (fun s => H.sel_le s u t v))

theorem weighted_scan (r : V → R) :
    ∑ t, ∑ v, D.share c z A r v t * (D.bonus c r v * D.alive c A r v t) ≤
      ∑ t, D.paid A r t (D.bonus c r) := by
  unfold RankKit.paid
  rw [Finset.sum_comm, Finset.sum_comm (f:= fun t v => A r v t * D.bonus c r v)]
  apply Finset.sum_le_sum
  intro v _
  have h := H.scan r v (D.share c z A r v) (H.share_nn r v) (Or.inr (H.share_le r v))
  have b := mul_le_mul_of_nonneg_right h (mul_nonneg (H.cn v) (D.gnn (r v)))
  rw [Finset.sum_mul,Finset.sum_mul] at b
  refine le_trans (le_of_eq ?_) b
  apply Fintype.sum_congr
  intro t
  unfold RankKit.bonus RankKit.alive
  ring

theorem aux_bound :
    D.meanG / 40 * (15/100 * D.P c z A - reward c z / 100) ≤
      D.X c A + 2 * D.K * (∑ u, ∑ t, z u t * D.av (fun r => D.rest c A r u t)) := by
  have bound : (∑ u, ∑ t, z u t * ∑ v, D.credit c A u t v) ≤ D.X c A := by
    rw [D.share_identity]
    exact D.av_mono H.weighted_scan
  refine le_trans ?_ (add_le_add bound (le_refl _))
  unfold RankKit.P reward
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun t _ => ?_
  have hh := mul_le_mul_of_nonneg_left (H.slot_charge t u) (H.zn u t)
  unfold RankKit.credit
  rw [← Finset.mul_sum]
  linarith only [hh]

end Profile
end Reuse

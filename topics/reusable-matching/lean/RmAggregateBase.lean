import RmTotals

noncomputable section
namespace Reuse
open scoped Classical

variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]

namespace RankKit
variable (D : RankKit R) (c : V → ℝ) (z : V → T → ℝ) (A : (V → R) → V → T → ℝ)

/-- Total expected assignments at weights depending on the rank vector. -/
def agPay (w : (V → R) → V → ℝ) : ℝ :=
  D.av (fun r => ∑ t, D.paid A r t (w r))

/-- The share charged to predecessors, at the same weights. -/
def agCap (w : (V → R) → V → ℝ) : ℝ :=
  ∑ u, ∑ t, z u t * D.av (fun r => D.capt c A r u t (w r))

theorem agPay_const : D.agPay A (fun _ => c) = D.W c A := by
  unfold agPay W
  congr 1
  funext r
  unfold paid reward
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun v => Fintype.sum_congr _ _ fun t => mul_comm _ _

theorem agPay_sub (w y : (V → R) → V → ℝ) :
    D.agPay A (fun r v => w r v - y r v) = D.agPay A w - D.agPay A y := by
  simp only [agPay, paid, mul_sub, Finset.sum_sub_distrib, D.av_sub]

theorem agPay_mul (b : ℝ) (w : (V → R) → V → ℝ) :
    D.agPay A (fun r v => b * w r v) = b * D.agPay A w := by
  simp only [agPay, paid, mul_left_comm (A _ _ _) b, ← Finset.mul_sum, D.av_mul]

theorem agCap_sub (w y : (V → R) → V → ℝ) :
    D.agCap c z A (fun r v => w r v - y r v) = D.agCap c z A w - D.agCap c z A y := by
  simp only [agCap, capt, mul_sub, Finset.sum_sub_distrib, D.av_sub]

theorem agCap_mul (b : ℝ) (w : (V → R) → V → ℝ) :
    D.agCap c z A (fun r v => b * w r v) = b * D.agCap c z A w := by
  simp only [agCap, capt, mul_left_comm (D.hit _ _ _ _ _ _) b, mul_left_comm (z _ _) b,
    ← Finset.mul_sum, D.av_mul]

end RankKit

namespace Profile
variable {D : RankKit R} {c : V → ℝ} {z : V → T → ℝ} {A : (V → R) → V → T → ℝ}
    (H : Profile D c z A)

include H

theorem ag_slot (b : T → ℝ) (bn : ∀ t, 0 ≤ b t) :
    (∑ u, ∑ t, z u t * b t) ≤ ∑ t, b t := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (bn t) (H.zsum t)

theorem ag_paid_nn (w : (V → R) → V → ℝ) (hn : ∀ r v, 0 ≤ w r v) (t : T) :
    0 ≤ D.av (fun r => D.paid A r t (w r)) :=
  D.av_nonneg fun r => Finset.sum_nonneg fun v _ => mul_nonneg (H.an r v t) (hn r v)

/-- At most one unit of benchmark mass can charge a slot. -/
theorem ag_cap_le (w : (V → R) → V → ℝ) (hn : ∀ r v, 0 ≤ w r v) :
    D.agCap c z A w ≤ D.agPay A w := by
  unfold RankKit.agPay
  rw [D.av_sum]
  refine le_trans ?_ (H.ag_slot _ (H.ag_paid_nn w hn))
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun t _ => ?_
  refine mul_le_mul_of_nonneg_left (D.av_mono fun r => ?_) (H.zn u t)
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (H.hit_le r u t v) (hn r v)

theorem ag_C_le : D.C c z A ≤ D.W c A := by
  rw [← D.agPay_const c A]
  exact H.ag_cap_le (fun _ => c) (fun _ v => H.cn v)

theorem unspent :
    (∑ u, ∑ t, z u t * D.av (fun r => D.rest c A r u t)) ≤ D.B c z A := by
  unfold RankKit.B RankKit.C
  rw [← D.agPay_const c A]
  unfold RankKit.agPay
  rw [D.av_sum]
  simp only [RankKit.rest, D.av_sub, mul_sub, Finset.sum_sub_distrib]
  exact sub_le_sub (H.ag_slot _ (H.ag_paid_nn (fun _ => c) (fun _ v => H.cn v))) le_rfl

/-- Apply the scan comparison at each rank vector, then charge all predecessor
losses at the full benchmark weights. -/
theorem ag_scan (w : (V → R) → V → ℝ) (hn : ∀ r v, 0 ≤ w r v)
    (hc : ∀ r v, w r v ≤ c v) :
    (∑ u, ∑ t, z u t * D.av (fun r => w r u)) - D.L c z A ≤ D.agPay A w := by
  have ranked (r : V → R) :
      (∑ u, ∑ t, (z u t * w r u - z u t * (c u * D.pre c A r u t))) ≤
        ∑ t, D.paid A r t (w r) := by
    unfold RankKit.paid
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => ?_
    have h := mul_le_mul_of_nonneg_right
      (H.scan r u (z u) (H.zn u) (Or.inl fun _ => le_rfl)) (hn r u)
    rw [Finset.sum_mul, Finset.sum_mul] at h
    refine le_trans (Finset.sum_le_sum fun t _ => ?_) h
    have hp : 0 ≤ D.pre c A r u t := Finset.sum_nonneg fun v _ => H.hit_nn r u t v
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc r u) hp) (H.zn u t)]
  have h := D.av_mono ranked
  simp only [Finset.sum_sub_distrib, D.av_sub, D.av_sum, D.av_mul] at h
  rw [RankKit.agPay, D.av_sum]
  exact h

theorem survival : reward c z - D.L c z A ≤ D.W c A := by
  have h := H.ag_scan (fun _ => c) (fun _ v => H.cn v) (fun _ _ => le_rfl)
  simpa only [D.av_const, D.agPay_const, reward, mul_comm (z _ _)] using h

end Profile
end Reuse

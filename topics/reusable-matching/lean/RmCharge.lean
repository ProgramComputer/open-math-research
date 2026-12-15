import RmTotals

noncomputable section
namespace Reuse
open scoped Classical
variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]
variable {D : RankKit R} {c : V → ℝ} {z : V → T → ℝ} {A : (V → R) → V → T → ℝ}

namespace Profile
variable (H : Profile D c z A)
include H

theorem rest_nn (r : V → R) (u : V) (t : T) : 0 ≤ D.rest c A r u t := by
  unfold RankKit.rest RankKit.paid RankKit.capt
  apply sub_nonneg.mpr
  exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (H.hit_le _ _ _ _) (H.cn w)

/-- Charge every slot lost after the owner to the resource which takes it. -/
theorem interposed (r : V → R) (t : T) (u v : V) :
    c v * (D.alive c A r u t - D.alive c A r v t) ≤ 2 * D.rest c A r u t := by
  unfold RankKit.alive RankKit.rest RankKit.paid RankKit.capt
  rw [sub_sub_sub_cancel_left]
  change c v * ((∑ w, D.hit c A r v t w) - ∑ w, D.hit c A r u t w) ≤ _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  unfold RankKit.hit
  by_cases h : D.before c r w u
  · rw [ite_eq_left h]
    split
    · simp
    · have hh := mul_nonneg (H.cn v) (H.an r w t)
      linarith
  · rw [ite_eq_right h]
    split
    next hw =>
      have hle : c v / 2 ≤ c w :=
        (D.pr_ge c (H.cn v) r).trans ((D.pr_ord c hw).trans (D.pr_le c (H.cn w) r))
      linarith [mul_le_mul_of_nonneg_right hle (H.an r w t)]
    · simpa using mul_nonneg (H.an r w t) (H.cn w)

theorem auxiliary_point (r : V → R) (t : T) (u v : V) (h : c u / 2 ≤ c v) :
    c u / 2 * (D.g (r v) * D.signal c A u t r) ≤
      D.zeroRank (r u) * (D.bonus c r v * D.alive c A r v t) + 2 * D.K * D.rest c A r u t := by
  have k : D.zeroRank (r u) * D.g (r v) ≤ D.K :=
    (mul_le_of_le_one_left (D.gnn _) (D.zerole _)).trans (D.upper _)
  have l := mul_le_mul_of_nonneg_left (H.interposed r t u v)
    (mul_nonneg (D.zeronn (r u)) (D.gnn (r v)))
  have b := mul_le_mul_of_nonneg_right k (H.rest_nn r u t)
  have d := mul_le_mul_of_nonneg_right h (mul_nonneg (D.gnn (r v)) (H.sig_nn u t r))
  unfold RankKit.signal at d ⊢
  unfold RankKit.bonus
  linarith only [d,l,b]

theorem pair_charge (t : T) (u v : V) :
    c u * (D.meanG / 40) * (D.mass c A u t - 1/20) * D.part c A u t v ≤
      D.av (fun r => (D.zeroRank (r u) * D.part c A u t v) *
        (D.bonus c r v * D.alive c A r v t)) +
      2 * D.K * D.av (fun r => D.rest c A r u t) * D.part c A u t v := by
  rw [show D.av (fun r => (D.zeroRank (r u) * D.part c A u t v) *
        (D.bonus c r v * D.alive c A r v t)) =
      D.av (fun r => D.zeroRank (r u) * (D.bonus c r v * D.alive c A r v t)) *
      D.part c A u t v by
        rw [← D.av_mul']
        congr 1
        funext r
        ring, ← add_mul]
  rcases (H.part_nn u t v).eq_or_lt with hn|hp
  · rw [← hn, mul_zero, mul_zero]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have e := mul_le_mul_of_nonneg_left (H.signal_moment hp) (div_nonneg (H.cn u) (by norm_num : (0:ℝ) ≤ 2))
  have k := D.av_mono (fun r => H.auxiliary_point r t u v (H.part_cond hp).2.2)
  rw [D.av_mul, D.av_add, D.av_mul (2*D.K)] at k
  linarith only [k,e]

theorem slot_charge (t : T) (u : V) :
    D.meanG / 40 * ((15/100) * (c u * D.mass c A u t) - c u / 100) ≤
      (∑ v, D.av (fun r => (D.zeroRank (r u) * D.part c A u t v) *
        (D.bonus c r v * D.alive c A r v t))) +
      2 * D.K * D.av (fun r => D.rest c A r u t) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => H.pair_charge t u v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have he : ∑ v, D.part c A u t v = D.mass c A u t := rfl
  rw [he] at h
  have ke : 0 ≤ D.K := by linarith [D.big]
  have nn := D.av_nonneg (fun r => H.rest_nn r u t)
  have b := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ke) nn) (H.mass_le u t)
  have sq := mul_nonneg (mul_nonneg D.mean_nn (H.cn u)) (sq_nonneg (D.mass c A u t - 1/10))
  linarith only [h,b,sq]
end Profile
end Reuse

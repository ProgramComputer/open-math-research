import RmAggregate
import RmAuxiliary

noncomputable section
namespace Reuse

/-- A small reward would force more than a tenth of the comparator's mass
into the selected set, which cannot be paid for by the discount moment. -/
theorem separation (e G M W L P Y : ℝ) (ep : 0 < e) (es : e ≤ 1)
    (gl : 10000 ≤ G) (mn : 0 ≤ M)
    (a : M - L ≤ W)
    (b : e * Y ≤ W - L + e * M)
    (c : e * (94/100 * M - W - 3 * P) ≤ W - L)
    (d : G / 40 * (15/100 * P - M / 100) ≤ Y) :
    (1/2 + e/100) * M ≤ W := by
  by_contra! fail
  have deficit : W - L < e * (M / 50) := by linarith only [a,fail]
  have small : W ≤ 51/100 * M := by
    linarith only [fail,mul_le_mul_of_nonneg_right es mn]
  have sel : 94/100 * M - W - 3 * P < M/50 :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt c deficit) ep.le
  have heavy : M/200 < 15/100 * P - M / 100 := by linarith only [sel,small,mn]
  have hg : 0 < G / 40 := by linarith only [gl]
  have yy : 5/4 * M < Y := by
    linarith only [mul_lt_mul_of_pos_left heavy hg,mul_le_mul_of_nonneg_right gl mn,d]
  linarith only [b,deficit,mul_lt_mul_of_pos_left yy ep,mul_nonneg ep.le mn]


variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]
variable {D : RankKit R} {c : V → ℝ} {z : V → T → ℝ} {A : (V → R) → V → T → ℝ}

theorem Profile.competitive (H : Profile D c z A) :
    (1/2 + D.eps/100) * reward c z ≤ D.W c A := by
  have ke : 0 ≤ 2 * D.K := by linarith [D.big]
  have es : D.eps ≤ 1 := by
    linarith only [D.epsK,D.eps_pos,mul_le_mul_of_nonneg_left D.big D.eps_pos.le]
  refine separation D.eps D.meanG _ _ _ _ _ D.eps_pos es D.mean_lb ?_ H.survival
    H.expenditure H.selected ?_
  · exact Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun t _ => mul_nonneg (H.cn u) (H.zn u t)
  · exact H.aux_bound.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left H.unspent ke))
end Reuse

import RmThresholdCore

/-! Two applications of the one-coordinate threshold estimate. -/

noncomputable section
namespace Reuse.Profile
open scoped Classical
variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]
    {D : RankKit R} {c : V → ℝ} {z : V → T → ℝ} {A : (V → R) → V → T → ℝ}
    (H : Profile D c z A)

omit [Fintype V] in
private theorem early_gap {r : V → R} {u v : V} (h : D.before c r v u) :
    c u - D.price c r v ≤ D.eps * c u * D.g (r u) := by
  have h' : D.price c r u ≤ D.price c r v :=
    h.elim (fun e => e.le) (fun e => e.1.ge)
  unfold RankKit.price at h' ⊢
  linarith

include H

/-- The expected loss from using the earlier winner's price is at most ε times
the reward of the resource under consideration. -/
theorem price_bound (u : V) (t : T) :
    c u * D.av (fun r => D.pre c A r u t) -
      D.av (fun r => D.capt c A r u t (D.price c r)) ≤ D.eps * c u := by
  let f (r : V → R) (v : V) :=
    c u * D.hit c A r u t v - D.hit c A r u t v * D.price c r v
  have hp (r : V → R) (v : V) (h : 0 < f r v) :
      D.before c r v u ∧ 0 * (D.eps * c u) < c u - D.price c r v ∧
      c u - D.price c r v ≤ D.eps * c u * D.g (r u) ∧
      f r v ≤ (c u - D.price c r v) * A r v t := by
    by_cases he : D.before c r v u
    · have hf : f r v = (c u - D.price c r v) * A r v t := by
        simp only [f, RankKit.hit, ite_eq_left he]
        ring
      refine ⟨he, ?_, early_gap he, hf.le⟩
      rw [zero_mul]
      apply lt_of_not_ge
      intro hs
      exact h.not_ge (hf.le.trans (mul_nonpos_of_nonpos_of_nonneg hs (H.an r v t)))
    · simp [f, RankKit.hit, he] at h
  have h := H.threshold_bound u t 0 1 (fun v i => c u - c v * (1 - D.eps * D.g i)) f
    le_rfl zero_le_one (fun x hx => D.tail x hx.le) hp
  simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, D.av_sub, D.av_mul, mul_one] at h
  exact h

private theorem price_ceiling (r : V → R) (v : V) : D.price c r v ≤ c v := by
  exact mul_le_of_le_one_right (H.cn v)
    (sub_le_self _ (mul_nonneg D.eps_pos.le (D.gnn _)))

/-- An unselected earlier resource pays the full charge. At rank zero its
low-rank credit is its reward. At positive rank its discount is at least ε. -/
private theorem unselected (r : V → R) (u v : V)
    (hs : ¬ (D.price c r v < c u ∧ c v * (1 - D.eps) < c u)) :
    c u - c v + D.eps * (c u - D.lo c r v) ≤ 0 := by
  have hv : c v * (1 - D.eps) ≤ c v :=
    mul_le_of_le_one_right (H.cn v) (sub_le_self _ D.eps_pos.le)
  rcases D.atoms (r v) with hg | hg
  · have h : c u ≤ c v := by
      apply le_of_not_gt
      intro ht
      exact hs ⟨(H.price_ceiling r v).trans_lt ht, hv.trans_lt ht⟩
    simp only [RankKit.lo, RankKit.zeroRank, ite_eq_left hg, mul_one]
    exact add_nonpos (sub_nonpos.mpr h) (mul_nonpos_of_nonneg_of_nonpos
      D.eps_pos.le (sub_nonpos.mpr h))
  · have hprice : D.price c r v ≤ c v * (1 - D.eps) := by
      apply mul_le_mul_of_nonneg_left _ (H.cn v)
      exact sub_le_sub_left (le_mul_of_one_le_right D.eps_pos.le hg) _
    have h : c u ≤ c v * (1 - D.eps) := by
      exact le_of_not_gt fun ht => hs ⟨hprice.trans_lt ht, ht⟩
    have hz : D.g (r v) ≠ 0 := by linarith
    simp only [RankKit.lo, RankKit.zeroRank, ite_eq_right hz, mul_zero, sub_zero]
    linarith only [h, mul_le_mul_of_nonneg_left (h.trans hv) D.eps_pos.le]

/-- For selected assignments only gaps above twice the discount scale can
leave a positive deficit. Those gaps use the sharper rank tail. -/
theorem rare_bound (u : V) (t : T) :
    D.eps * (c u * D.av (fun r => D.pre c A r u t) - 3 * c u * D.mass c A u t -
      D.av (fun r => D.capt c A r u t (D.lo c r))) ≤
      D.av (fun r => D.capt c A r u t c) - c u * D.av (fun r => D.pre c A r u t) +
        D.eps * c u / 100 := by
  let f (r : V → R) (v : V) :=
    D.eps * (c u * D.hit c A r u t v - 3 * c u * D.sel c A r u t v -
      D.hit c A r u t v * D.lo c r v) -
      (D.hit c A r u t v * c v - c u * D.hit c A r u t v)
  have hp (r : V → R) (v : V) (h : 0 < f r v) :
      D.before c r v u ∧ 2 * (D.eps * c u) < c u - c v ∧
      c u - c v ≤ D.eps * c u * D.g (r u) ∧ f r v ≤ (c u - c v) * A r v t := by
    by_cases he : D.before c r v u
    · have hu : c u - c v ≤ D.eps * c u * D.g (r u) :=
        (sub_le_sub_left (H.price_ceiling r v) _).trans (early_gap he)
      have hy := H.an r v t
      by_cases hs : D.price c r v < c u ∧ c v * (1 - D.eps) < c u
      · have hl : 0 ≤ D.lo c r v := mul_nonneg (H.cn v) (D.zeronn _)
        have hz := mul_nonneg D.eps_pos.le (mul_nonneg hy hl)
        have hf : f r v = A r v t * ((c u - c v) - 2 * (D.eps * c u)) -
            D.eps * (A r v t * D.lo c r v) := by
          simp only [f, RankKit.sel, RankKit.hit, ite_eq_left hs, ite_eq_left he]
          ring
        refine ⟨he, ?_, hu, ?_⟩
        · apply lt_of_not_ge
          intro hsmall
          have hbad := mul_nonpos_of_nonneg_of_nonpos hy (sub_nonpos.mpr hsmall)
          rw [hf] at h
          exact h.not_ge (sub_nonpos.mpr (hbad.trans hz))
        · rw [hf, mul_comm (c u - c v)]
          exact (sub_le_self _ hz).trans (mul_le_mul_of_nonneg_left
            (sub_le_self _ (mul_nonneg (by norm_num) (mul_nonneg D.eps_pos.le (H.cn u)))) hy)
      · have hf : f r v = A r v t * (c u - c v + D.eps * (c u - D.lo c r v)) := by
          simp only [f, RankKit.sel, RankKit.hit, ite_eq_right hs, ite_eq_left he]
          ring
        exact (h.not_ge (hf.le.trans (mul_nonpos_of_nonneg_of_nonpos hy
          (H.unselected r u v hs)))).elim
    · simp [f, RankKit.sel, RankKit.hit, he] at h
  have h := H.threshold_bound u t 2 (1 / 100) (fun v _ => c u - c v) f
    (by norm_num) (by norm_num) D.rare hp
  have hmass : D.av (fun r => ∑ v, D.sel c A r u t v) = D.mass c A u t :=
    D.av_sum (fun r v => D.sel c A r u t v)
  simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, D.av_sub, D.av_mul, hmass] at h
  rw [← sub_le_iff_le_add', div_eq_mul_one_div]
  exact h

end Reuse.Profile

import KLift

/-!
# Positivity between consecutive nodes

If Tq = q − q'/r is nonnegative on an interval, then q cannot go
from a nonpositive value to a nonnegative one unless q is identically
zero. We prove this by stripping linear factors at either endpoint.
-/

noncomputable section
namespace Threshold
open Polynomial Filter
open scoped Topology

lemma grid_continuous (q : ℝ[X]) : Continuous fun x => q.eval x := by
  simp only [eval_eq_sum]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_pow _)

private lemma no_right {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (q : ℝ[X]) (hz : q.eval a = 0)
    (hp : ∀ x : ℝ, a < x → x ≤ b → 0 < q.eval x)
    (ht : ∀ x : ℝ, a ≤ x → x ≤ b → 0 ≤ (T r q).eval x) : False := by
  obtain ⟨g,hq⟩ := dvd_iff_isRoot.mpr (show q.IsRoot a from hz)
  have hg (x : ℝ) (h : a < x) (h' : x ≤ b) : 0 < g.eval x := by
    have H := hp x h h'
    rw [hq, eval_mul, eval_sub, eval_X, eval_C] at H
    exact pos_of_mul_pos_right H (sub_pos.mpr h).le
  have htg (x : ℝ) (h : a < x) (h' : x ≤ b) : 0 ≤ (T r g).eval x := by
    have H := ht x h.le h'
    rw [hq,T_linear,eval_sub,eval_mul,eval_sub,eval_X,eval_C,eval_mul,eval_C] at H
    exact nonneg_of_mul_nonneg_right
      ((mul_pos (inv_pos.mpr hr) (hg x h h')).le.trans (sub_nonneg.mp H)) (sub_pos.mpr h)
  have H := ht a le_rfl hab.le
  rw [hq,T_linear,eval_sub,eval_mul,eval_sub,eval_X,eval_C,eval_mul,eval_C,
    sub_self,zero_mul,zero_sub] at H
  have z : g.eval a = 0 := by
    refine le_antisymm (nonpos_of_mul_nonpos_right (neg_nonneg.mp H) (inv_pos.mpr hr)) ?_
    apply ge_of_tendsto ((grid_continuous g).continuousWithinAt (s := Set.Ioi a))
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx using (hg x hx.1 hx.2.le).le
  have hn : g ≠ 0 := by
    intro he
    simpa [he] using hg b hab le_rfl
  have hdeg : g.natDegree < q.natDegree := by
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C]
    omega
  refine no_right hr hab g z hg fun x h h' => ?_
  rcases h.eq_or_lt with h | h
  · subst x
    apply ge_of_tendsto ((grid_continuous (T r g)).continuousWithinAt (s := Set.Ioi a))
    filter_upwards [Ioo_mem_nhdsGT hab] with y hy using htg y hy.1 hy.2.le
  exact htg x h h'
termination_by q.natDegree

private lemma no_left {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (q : ℝ[X]) (hz : q.eval b = 0)
    (hp : ∀ x : ℝ, a ≤ x → x < b → q.eval x < 0)
    (ht : ∀ x : ℝ, a ≤ x → x ≤ b → 0 ≤ (T r q).eval x) : False := by
  obtain ⟨g',hq'⟩ := dvd_iff_isRoot.mpr (show q.IsRoot b from hz)
  let g := -g'
  have hq : q = -((X - C b) * g) := by simp [g,hq']
  have hg (x : ℝ) (h : a ≤ x) (h' : x < b) : g.eval x < 0 := by
    have H := hp x h h'
    rw [hq, eval_neg, eval_mul, eval_sub, eval_X, eval_C, ← neg_mul] at H
    exact neg_of_mul_neg_right H (neg_nonneg.mpr (sub_nonpos.mpr h'.le))
  have he (x : ℝ) : (T r q).eval x = (b - x) * (T r g).eval x + r⁻¹ * g.eval x := by
    rw [hq, ← neg_one_smul ℝ, T_smul, T_linear, ← C_mul', eval_mul, eval_C,
      eval_sub,eval_mul,eval_sub,eval_X,eval_C,eval_mul,eval_C]
    ring
  have htg (x : ℝ) (h : a ≤ x) (h' : x < b) : 0 ≤ (T r g).eval x := by
    have H := ht x h h'.le
    rw [he] at H
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h')
    linarith [mul_neg_of_pos_of_neg (inv_pos.mpr hr) (hg x h h')]
  have H := ht b hab.le le_rfl
  rw [he,sub_self,zero_mul,zero_add] at H
  have z : g.eval b = 0 := by
    refine le_antisymm ?_ (nonneg_of_mul_nonneg_right H (inv_pos.mpr hr))
    apply le_of_tendsto ((grid_continuous g).continuousWithinAt (s := Set.Iio b))
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx using (hg x hx.1.le hx.2).le
  have hn : g ≠ 0 := by
    intro he'
    simpa [he'] using hg a le_rfl hab
  have hdeg : g.natDegree < q.natDegree := by
    rw [hq,natDegree_neg ((X - C b) * g),natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C]
    omega
  refine no_left hr hab g z hg fun x h h' => ?_
  rcases h'.lt_or_eq with h' | h'
  · exact htg x h h'
  subst x
  apply ge_of_tendsto ((grid_continuous (T r g)).continuousWithinAt (s := Set.Iio b))
  filter_upwards [Ioo_mem_nhdsLT hab] with y hy using htg y hy.1.le hy.2
termination_by q.natDegree
decreasing_by exact hdeg

private lemma vanish_interval {a b : ℝ} (hab : a < b) (q : ℝ[X])
    (hz : ∀ x : ℝ, a ≤ x → x ≤ b → q.eval x = 0) : q = 0 := by
  by_contra hn
  obtain ⟨g,hq⟩ := dvd_iff_isRoot.mpr (show q.IsRoot a from hz _ le_rfl hab.le)
  have hg : g ≠ 0 := fun he => hn (by rw [hq,he,mul_zero])
  have hdeg : g.natDegree < q.natDegree := by
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hg,natDegree_X_sub_C]
    omega
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  refine hg (vanish_interval hc' g fun x h h' => ?_)
  have H := hz x (hc.le.trans h) h'
  rw [hq,eval_mul,eval_sub,eval_X,eval_C] at H
  exact (mul_eq_zero.mp H).resolve_left (sub_pos.mpr (hc.trans_le h)).ne'
termination_by q.natDegree

lemma grid_cross {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (q : ℝ[X]) (hne : q ≠ 0) (ha : q.eval a ≤ 0) (hb : 0 ≤ q.eval b) :
    ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧ (T r q).eval x < 0 := by
  by_contra! ht
  apply hne
  refine vanish_interval hab q fun x hx hx' => ?_
  rcases lt_trichotomy (q.eval x) 0 with hn | hz | hp
  · let S := Set.Icc x b ∩ {y | q.eval y = 0}
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hx' (grid_continuous q).continuousOn
      (show (0 : ℝ) ∈ Set.Icc (q.eval x) (q.eval b) from ⟨hn.le,hb⟩)
    have hc : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_eq (grid_continuous q) continuous_const)
    obtain ⟨z,⟨⟨hxz,hzb⟩,hz⟩,hm⟩ := hc.exists_isMinOn ⟨y,hy,hy'⟩ continuous_id.continuousOn
    change q.eval z = 0 at hz
    refine (no_left hr (hxz.lt_of_ne fun he => hn.ne (he.symm ▸ hz)) q hz ?_
      (fun w hw hw' => ht w (hx.trans hw) (hw'.trans hzb))).elim
    intro w hw hw'
    by_contra! h
    obtain ⟨t,ht',ht''⟩ := intermediate_value_Icc hw (grid_continuous q).continuousOn
      (show (0 : ℝ) ∈ Set.Icc (q.eval x) (q.eval w) from ⟨hn.le,h⟩)
    exact (ht'.2.trans_lt hw').not_ge
      (hm (show t ∈ S from ⟨⟨ht'.1,ht'.2.trans (hw'.le.trans hzb)⟩,ht''⟩))
  · exact hz
  · let S := Set.Icc a x ∩ {y | q.eval y = 0}
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hx (grid_continuous q).continuousOn
      (show (0 : ℝ) ∈ Set.Icc (q.eval a) (q.eval x) from ⟨ha,hp.le⟩)
    have hc : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_eq (grid_continuous q) continuous_const)
    obtain ⟨z,⟨⟨haz,hzx⟩,hz⟩,hm⟩ := hc.exists_isMaxOn ⟨y,hy,hy'⟩ continuous_id.continuousOn
    change q.eval z = 0 at hz
    refine (no_right hr (hzx.lt_of_ne fun he => hp.ne' (he ▸ hz)) q hz ?_
      (fun w hw hw' => ht w (haz.trans hw) (hw'.trans hx'))).elim
    intro w hw hw'
    by_contra! h
    obtain ⟨t,ht',ht''⟩ := intermediate_value_Icc hw' (grid_continuous q).continuousOn
      (show (0 : ℝ) ∈ Set.Icc (q.eval w) (q.eval x) from ⟨h,hp.le⟩)
    exact (hw.trans_le ht'.1).not_ge
      (hm (show t ∈ S from ⟨⟨(haz.trans hw.le).trans ht'.1,ht'.2⟩,ht''⟩))

lemma grid_lead {q : ℝ[X]} (hne : q ≠ 0) (h : ∀ i : ℕ, 0 ≤ q.eval (i:ℝ)) :
    0 < q.leadingCoeff := by
  apply lt_of_le_of_ne _ (leadingCoeff_ne_zero.mpr hne).symm
  apply ge_of_tendsto (q.tendsTo_atTop_div_nhds_leadingCoeff.comp tendsto_natCast_atTop_atTop)
  filter_upwards with i using div_nonneg (h i) (pow_nonneg (Nat.cast_nonneg i) _)

lemma T_deg (r : ℝ) (q : ℝ[X]) : (T r q).natDegree = q.natDegree :=
  iter_natDegree r 1 q

lemma T_lead (r : ℝ) (q : ℝ[X]) : (T r q).leadingCoeff = q.leadingCoeff :=
  iter_lead r 1 q

lemma T_ne {q : ℝ[X]} (r : ℝ) (hne : q ≠ 0) : T r q ≠ 0 := by
  rw [← leadingCoeff_ne_zero,T_lead]
  exact leadingCoeff_ne_zero.mpr hne

lemma grid_half {r : ℝ} (hr : 0 < r) (q : ℝ[X]) (hne : q ≠ 0)
    (h : ∀ x : ℝ, 0 ≤ x → 0 ≤ (T r q).eval x) : 0 < q.eval 0 := by
  have hl := grid_lead (T_ne r hne) (fun i => h i (Nat.cast_nonneg i))
  rw [T_lead] at hl
  obtain ⟨i,hi,hi'⟩ := ((cells_eventually_pos 0 r hl).and (eventually_gt_atTop (0:ℕ))).exists
  by_contra! hz
  obtain ⟨x,hx,_,hx'⟩ := grid_cross hr (Nat.cast_pos.mpr hi') q hne hz
    (hi 0 (Set.mem_Iic.mpr le_rfl)).le
  exact hx'.not_ge (h x hx)

end Threshold

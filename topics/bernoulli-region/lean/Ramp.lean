import Cap

noncomputable section
namespace Tilt
open Real Set Filter Topology

structure Ready (m d : ℝ) : Prop where
  nonneg : 0 ≤ m
  bound : m ≤ 1
  height : 0 ≤ d
  corner : m = 1 → d = 0
  center : m = 0 → 3 * d ^ 2 ≤ 1
  valid : Valid m d

private theorem line_cont (m : ℝ) {u : ℝ} (hu : 0 < u) : ContinuousAt (line m) u :=
  ((continuousAt_const.sub Q_cont.continuousAt).sqrt).mul
    ((X_cont.continuousAt.div continuousAt_id hu.ne').sub continuousAt_const)

private theorem line_inc {m u : ℝ} (hu : 0 < u) (hm : m ≤ L u) :
    0 < deriv (line m) u := by
  have hp := sub_pos.mpr (Q_lt_one hu)
  have hr := sqrt_pos_of_pos hp
  have hq := Q_pos hu
  have hs := Real.sq_sqrt hp.le
  have h1 : HasDerivAt (fun z => sqrt (1 - Q z)) (L u * Q u / sqrt (1 - Q u)) u := by
    refine (((derivQ hu).const_sub (1 : ℝ)).sqrt hp.ne').congr_deriv ?_
    field_simp
  have h2 : HasDerivAt (fun z => X z / z - m) (-Q u / u^2) u := by
    refine (((derivX hu).div (hasDerivAt_id' u) hu.ne').sub_const m).congr_deriv ?_
    field_simp
    ring
  rw [show line m = (fun z => sqrt (1 - Q z)) * (fun z => X z / z - m) from rfl,
    (h1.mul h2).deriv]
  have le : 1 / u ≤ X u / u - m := by
    rw [X]
    field_simp
    linarith [mul_le_mul_of_nonneg_left hm hu.le]
  have h : 1 - Q u < u * L u := by
    have he := X_add_Q hu
    rw [X] at he
    linarith
  apply lt_of_lt_of_le _ (add_le_add
    (mul_le_mul_of_nonneg_left le (div_pos (mul_pos (L_pos hu) hq) hr).le) le_rfl)
  field_simp
  rw [hs]
  linarith only [mul_pos hq (sub_pos.mpr h)]

theorem line_left {m d u : ℝ} (h : Ready m d) (hu : 0 < u) (he : L u = m) :
    d ≤ line m u := by
  have hm : m < 1 := he ▸ L_lt_one hu
  apply ge_of_tendsto ((line_cont m hu).continuousWithinAt (s := Iio u))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu), self_mem_nhdsWithin]
    with v hv hvu
  change 0 < v at hv
  change v < u at hvu
  obtain ⟨a,ha,hav,hmv⟩ := aux_ivt hv hm ((L_mono hv.le hu.le hvu).trans_eq he)
  have hd := h.valid a v ha hav hmv
  have hq : Q v ≤ Q v / Q a := (le_div_iff₀ (Q_pos ha)).mpr
    (mul_le_of_le_one_right (Q_pos hv).le (Q_lt_one ha).le)
  have hj : X v / v - m = J a / v := by rw [hmv, absc]; ring
  rw [line, hj, mul_div_assoc']
  apply hd.le.trans
  rw [high, mul_comm (sqrt _)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub_left hq _)) (J_pos ha).le) hv.le

theorem line_at {u : ℝ} (hu : 0 < u) : line (L u) u = sqrt (1 - Q u) / u := by
  rw [line, X]
  field_simp
  ring

theorem Ready.line_bound {m d u : ℝ} (h : Ready m d) (hu : 0 < u) (hm : m ≤ L u) :
    d ≤ line m u := by
  rcases h.nonneg.eq_or_lt with h0|h0
  · rw [← h0]
    exact cap_zero hu (h.center h0.symm)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hu.le L_cont.continuousOn
    ⟨show L 0 ≤ m by rw [L_zero]; exact h.nonneg, hm⟩
  have hp : 0 < v := lt_of_le_of_ne hv.1 fun hz => h0.ne (L_zero.symm.trans
    ((congrArg L hz).trans he))
  have hi : StrictMonoOn (line m) (Icc v u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (line_cont _ (hp.trans_le ht.1)).continuousWithinAt
    intro t ht
    rw [interior_Icc, mem_Ioo] at ht
    have ht' := hp.trans ht.1
    exact line_inc ht' (he.symm.trans_le (L_mono hp.le ht'.le ht.1).le)
  exact (line_left h hp he).trans (hi.monotoneOn (left_mem_Icc.mpr hv.2)
    (right_mem_Icc.mpr hv.2) hv.2)

theorem Ready.cap_lt {m d : ℝ} (h : Ready m d) (hm : 0 < m) :
    3 * d^2 < 1 := by
  rcases h.bound.eq_or_lt with he|he
  · rw [h.corner he]
    norm_num
  let z := 1 / (1-m)
  have hz : 0 < z := one_div_pos.mpr (sub_pos.mpr he)
  have hl : m < L z := by
    have hz' : z * (1-m) = 1 := one_div_mul_cancel (sub_pos.mpr he).ne'
    have hj := J_pos hz
    rw [J, X] at hj
    exact (mul_lt_mul_iff_of_pos_left hz).mp (by linarith)
  obtain ⟨v,hv,he'⟩ := intermediate_value_Icc hz.le L_cont.continuousOn
    ⟨show L 0 ≤ m by rw [L_zero]; exact h.nonneg, hl.le⟩
  have hp : 0 < v := lt_of_le_of_ne hv.1 fun hv' => hm.ne (L_zero.symm.trans
    ((congrArg L hv').trans he'))
  have hb := h.line_bound hp he'.symm.le
  rw [← he', line_at hp, le_div_iff₀ hp] at hb
  have hb' := pow_le_pow_left₀ (mul_nonneg h.height hp.le) hb 2
  rw [mul_pow, Real.sq_sqrt (sub_pos.mpr (Q_lt_one hp)).le] at hb'
  apply (mul_lt_mul_iff_of_pos_right (sq_pos_of_pos hp)).mp
  linarith [cap_strict hp]

end Tilt
end

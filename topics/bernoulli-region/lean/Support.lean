import Slice
import Ramp

noncomputable section
namespace Tilt
open Real Set

variable {r a b : ℝ}

def score (r a b : ℝ) := ordinate r b + weight r a * base r b

theorem Rate.score_cont (hr : Rate r) (a : ℝ) : ContinuousOn (score r a) (Ici 0) :=
  hr.ord_cont.add (continuousOn_const.mul hr.base_cont)

theorem Rate.score_deriv (hr : Rate r) (a : ℝ) (hb : 0 < b) :
    HasDerivAt (score r a) ((weight r a - weight r b) * speed r b) b := by
  refine ((hr.ord_deriv hb).add ((hr.base_deriv hb).const_mul (weight r a))).congr_deriv ?_
  ring

theorem Rate.left (hr : Rate r) (_ha : 0 < a) :
    StrictMonoOn (score r a) (Icc 0 a) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((hr.score_cont a).mono Icc_subset_Ici_self)
  intro b hb
  rw [interior_Icc, mem_Ioo] at hb
  rw [(hr.score_deriv a hb.1).deriv]
  exact mul_pos (sub_pos.mpr (hr.weight_mono hb.1 hb.2)) (hr.speed_pos hb.1)

theorem Rate.right (hr : Rate r) (ha : 0 < a) :
    StrictAntiOn (score r a) (Ici a) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) ((hr.score_cont a).mono (Ici_subset_Ici.mpr ha.le))
  intro b hb
  rw [interior_Ici, mem_Ioi] at hb
  rw [(hr.score_deriv a (ha.trans hb)).deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (hr.weight_mono ha hb)) (hr.speed_pos (ha.trans hb))

theorem Rate.tangent (hr : Rate r) (ha : 0 < a) (hb : 0 ≤ b) :
    score r a b ≤ score r a a := by
  rcases le_total b a with h|h
  · exact (hr.left ha).monotoneOn ⟨hb,h⟩ (right_mem_Icc.mpr ha.le) h
  exact (hr.right ha).antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h

theorem Rate.reach (hr : Rate r) {m : ℝ} (h0 : base r 0 < m) (hm : m < 1) :
    ∃ b, 0 < b ∧ base r b = m := by
  let z := 1 / (1-m)
  have hz : 0 < z := one_div_pos.mpr (sub_pos.mpr hm)
  have hs := hr.after hz.le
  have hg : m < base r z := by
    have hs' : 1 < (1-m) * along r z := (div_lt_iff₀' (sub_pos.mpr hm)).mp hs
    have hl : J z - J (along r z) < 1 := sub_lt_iff_lt_add.mpr
      ((J_lt_one hz).trans (lt_add_of_pos_right _ (J_pos (hz.trans hs))))
    have hgap := absc_gap (a := z) (hz.trans hs)
    unfold base
    linarith [(div_lt_iff₀ (hz.trans hs)).mpr (hl.trans hs')]
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc hz.le (hr.base_cont.mono Icc_subset_Ici_self)
    ⟨h0.le, hg.le⟩
  exact ⟨b, lt_of_le_of_ne hb.1 (fun he' => h0.ne ((congrArg (base r) he').trans he)), he⟩

/-- Strict separation of the endpoint follows from an exact identity
for the tangent slope. -/
theorem Rate.tip (hr : Rate r) (ha : 0 < a) :
    weight r a < score r a a := by
  let s := along r a
  have has : a < s := hr.after ha.le
  have hs := ha.trans has
  have hl := L_pos ha
  have hc := C_pos ha
  have hcs : C s < bend r a * C a := by
    have hx : bend r a * C a = C a + (1 + 1 / L a) * (X s - X a) := by
      change (1 + ((1 + 1 / L a) / C a) * (X s - X a)) * C a = _
      field_simp
    rw [hx]
    apply (mul_lt_mul_iff_of_pos_left hl).mp
    have he : L a * (C a + (1 + 1 / L a) * (X s - X a)) - L a * C s =
        s * (L s - L a) := by
      unfold C X
      field_simp
      ring
    linarith only [he, mul_pos hs (sub_pos.mpr (L_mono ha.le hs.le has))]
  have hj : r * J a < bend r a * J s := by
    apply (mul_lt_mul_iff_of_pos_right hc).mp
    have he : J s * C s = r * (J a * C a) := by
      rw [J_mul_C, J_mul_C]
      exact hr.rel ha.le
    linarith only [he, mul_lt_mul_of_pos_left hcs (J_pos hs)]
  have hw : weight r a * (1 - base r a) < ordinate r a := by
    rw [base, absc_gap hs, weight, ordinate]
    have hd := sub_pos.mpr (hr.lt.trans (hr.bend_gt ha))
    have hp := sqrt_pos_of_pos (sub_pos.mpr hr.lt)
    change sqrt (1-r) * (bend r a / (bend r a - r)) * ((J a - J s) / s) <
      J a * sqrt (1-r) / s
    field_simp
    linarith only [hj]
  unfold score
  linarith only [hw]

theorem Rate.support (hr : Rate r) (ha : 0 < a) {m d : ℝ} (h : Ready m d) :
    d + weight r a * m < score r a a := by
  rcases h.bound.eq_or_lt with he|he
  · rw [h.corner he, he, mul_one, zero_add]
    exact hr.tip ha
  rcases le_or_gt m (base r 0) with hm|hm
  · have hs := hr.along_pos (a := 0) le_rfl
    have hb : base r 0 = L (along r 0) := absc_zero hs
    have hl := h.line_bound hs (hm.trans_eq hb)
    have ht : line m (along r 0) =
        ordinate r 0 + sqrt (1 - r) * (base r 0 - m) := by
      rw [line, hr.rel le_rfl, Q_zero, mul_one, ordinate, J_zero, hb, X]
      field_simp
      ring
    have hw := mul_le_mul_of_nonneg_right (hr.weight_gt ha).le (sub_nonneg.mpr hm)
    apply lt_of_le_of_lt _ (hr.left ha (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha)
    unfold score
    linarith only [ht, hl, hw]
  obtain ⟨b,hb,hbm⟩ := hr.reach hm he
  have hd := h.valid b _ hb (hr.after hb.le) hbm.symm
  rw [hr.ord_eq hb.le] at hd
  rw [← hbm]
  exact lt_of_lt_of_le (add_lt_add_left hd _) (hr.tangent ha hb.le)

theorem Ready.mix {m d n e t : ℝ} (h : Ready m d) (j : Ready n e) (ht : 0 < t)
    (ht' : t < 1) {u v : ℝ} (hu : u ≤ (1-t)*m + t*n) (hv : v ≤ (1-t)*d + t*e) :
    Valid u v := by
  intro a s ha has he
  have hs := ha.trans has
  let r := Q s / Q a
  have hr : Rate r := ⟨div_pos (Q_pos hs) (Q_pos ha),
    (div_lt_one (Q_pos ha)).mpr (Q_anti ha.le hs.le has)⟩
  have hg : along r a = s := by
    apply Q_anti.injOn (hr.along_pos ha.le).le hs.le
    rw [hr.rel ha.le]
    exact div_mul_cancel₀ _ (Q_pos ha).ne'
  rw [← hg, hr.ord_eq ha.le]
  have hb : u = base r a := by rw [base, hg, he]
  have hp := (sqrt_nonneg _).trans (hr.weight_gt ha).le
  have h1 := mul_lt_mul_of_pos_left (hr.support ha h) (sub_pos.mpr ht')
  have h2 := mul_lt_mul_of_pos_left (hr.support ha j) ht
  unfold score at h1 h2
  have h3 := mul_le_mul_of_nonneg_left hu hp
  rw [hb] at h3
  linarith only [h1,h2,h3,hv]

end Tilt
end

import Cap

noncomputable section
namespace Tilt
open Real Set Filter Topology

private theorem exists_Q {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ u, 0 < u ∧ Q u = y := by
  let z := 3 / y
  have hz : 0 < z := div_pos (by norm_num) hy.1
  have hzy : z * y = 3 := div_mul_cancel₀ _ hy.1.ne'
  have hq : Q z ≤ y := by
    have ht : z < 3 + z^2 := by nlinarith [sq_nonneg (z - 1)]
    have hj := mul_lt_mul_of_pos_left ht hy.1
    apply (mul_le_mul_iff_of_pos_right (show (0:ℝ) < 3 + z^2 by positivity)).mp
    linarith [Q_bound hz]
  have hy0 : y < Q 0 := by rw [Q_zero]; exact hy.2
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hz.le Q_cont.continuousOn ⟨hq,hy0.le⟩
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,he⟩
  intro h
  exact hy0.ne (he.symm.trans (congrArg Q h.symm))

def unQ (y : ℝ) := if h : y ∈ Ioo (0 : ℝ) 1 then (exists_Q h).choose else 0

theorem unQ_spec {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < unQ y ∧ Q (unQ y) = y := by
  rw [unQ, dite_eq_left hy]
  exact (exists_Q hy).choose_spec

theorem unQ_cont {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : ContinuousAt unQ y := by
  obtain ⟨hp,he⟩ := unQ_spec hy
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hb' : b ≤ 0
    · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact hb'.trans_lt (unQ_spec hz).1
    have hq : y < Q b := by rw [← he]; exact Q_anti (le_of_not_ge hb') hp.le hb
    filter_upwards [isOpen_Ioo.mem_nhds hy, gt_mem_nhds hq] with z hz hz'
    obtain ⟨ht,eq⟩ := unQ_spec hz
    by_contra! h
    have hle := Q_anti.antitoneOn ht.le (le_of_not_ge hb') h
    exact (not_lt.mpr (hle.trans_eq eq)) hz'
  · intro b hb
    have hb' := hp.trans hb
    have hq : Q b < y := by rw [← he]; exact Q_anti hp.le hb'.le hb
    filter_upwards [isOpen_Ioo.mem_nhds hy, lt_mem_nhds hq] with z hz hz'
    obtain ⟨ht,eq⟩ := unQ_spec hz
    by_contra! h
    have hle := Q_anti.antitoneOn hb'.le ht.le h
    exact (not_lt.mpr (eq.symm.trans_le hle)) hz'

theorem unQ_deriv {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt unQ (-2 * L (unQ y) * Q (unQ y))⁻¹ y := by
  have hp := (unQ_spec hy).1
  apply HasDerivAt.of_local_left_inverse (unQ_cont hy) (derivQ hp)
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (L_pos hp).ne') (Q_pos hp).ne'
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact (unQ_spec hz).2

structure Rate (r : ℝ) : Prop where
  pos : 0 < r
  lt : r < 1

variable {r : ℝ}
def along (r a : ℝ) := unQ (r * Q a)

theorem Rate.inside (hr : Rate r) {a : ℝ} (ha : 0 ≤ a) : r * Q a ∈ Ioo (0 : ℝ) 1 := by
  have h := Q_anti.antitoneOn (le_refl (0:ℝ)) ha ha
  rw [Q_zero] at h
  exact ⟨mul_pos hr.pos (Q_pos0 ha), (mul_le_of_le_one_right hr.pos.le h).trans_lt hr.lt⟩

theorem Rate.rel (hr : Rate r) {a : ℝ} (ha : 0 ≤ a) : Q (along r a) = r * Q a :=
  (unQ_spec (hr.inside ha)).2

theorem Rate.after (hr : Rate r) {a : ℝ} (ha : 0 ≤ a) : a < along r a := by
  have hpos : 0 < along r a := (unQ_spec (hr.inside ha)).1
  by_contra! h
  have hl := Q_anti.antitoneOn hpos.le ha h
  rw [hr.rel ha] at hl
  exact (mul_lt_of_lt_one_left (Q_pos0 ha) hr.lt).not_ge hl

theorem Rate.along_pos (hr : Rate r) {a : ℝ} (ha : 0 ≤ a) : 0 < along r a :=
  ha.trans_lt (hr.after ha)

theorem Rate.cont (hr : Rate r) {a : ℝ} (ha : 0 ≤ a) : ContinuousAt (along r) a :=
  (unQ_cont (hr.inside ha)).comp (f := fun t => r * Q t) (continuousAt_const.mul Q_cont.continuousAt)

theorem Rate.along_deriv (hr : Rate r) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (along r) (L a / L (along r a)) a := by
  have h := (unQ_deriv (hr.inside ha.le)).comp (h := fun t => r * Q t) a ((derivQ ha).const_mul r)
  change HasDerivAt (along r) ((-2 * L (along r a) * Q (along r a))⁻¹ *
    (r * (-2 * L a * Q a))) a at h
  refine h.congr_deriv ?_
  have hp := L_pos (hr.along_pos ha.le)
  have hq := Q_pos ha
  have hrp := hr.pos
  rw [hr.rel ha.le]
  field_simp

end Tilt
end

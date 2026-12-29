import Hyper
import Shape

noncomputable section
namespace Tilt
open Real Set

theorem X_cont : Continuous X :=
  continuous_const.add (continuous_id.mul L_cont)

theorem Q_cont : Continuous Q :=
  (X_cont.pow 2).sub (continuous_id.pow 2)

theorem J_cont : Continuous J := X_cont.sub continuous_id

theorem J_mul_C (u : ℝ) : J u * C u = Q u := by
  unfold J C Q
  ring

theorem L_mono : StrictMonoOn L (Ici (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) L_cont.continuousOn
  intro u hu
  rw [interior_Ici, mem_Ioi] at hu
  rw [(derivL hu).deriv]
  exact div_pos (sub_pos.mpr (Q_lt_one hu)) (sq_pos_of_pos hu)

theorem X_mono : StrictMonoOn X (Ici (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) X_cont.continuousOn
  intro u hu
  rw [interior_Ici, mem_Ioi] at hu
  rw [(derivX hu).deriv]
  exact div_pos (sub_pos.mpr ((Q_lt_one hu).trans (X_gt_one hu))) hu

theorem Q_anti : StrictAntiOn Q (Ici (0 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) Q_cont.continuousOn
  intro u hu
  rw [interior_Ici, mem_Ioi] at hu
  rw [(derivQ hu).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (L_pos hu)) (Q_pos hu)

theorem J_anti : StrictAntiOn J (Ici (0 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) J_cont.continuousOn
  intro u hu
  rw [interior_Ici, mem_Ioi] at hu
  rw [(derivJ hu).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (add_pos one_pos (L_pos hu))) (J_pos hu)

theorem Q_pos0 {u : ℝ} (hu : 0 ≤ u) : 0 < Q u := by
  rcases hu.eq_or_lt with h|h
  · rw [← h, Q_zero]
    exact one_pos
  exact Q_pos h

theorem J_pos0 {u : ℝ} (hu : 0 ≤ u) : 0 < J u := by
  rcases hu.eq_or_lt with h|h
  · rw [← h, J_zero]
    exact one_pos
  exact J_pos h

theorem absc_zero {s : ℝ} (hs : 0 < s) : absc 0 s = L s := by
  rw [absc, J_zero, X]
  field_simp
  <;> ring

theorem absc_gap {a s : ℝ} (hs : 0 < s) :
    1 - absc a s = (J a - J s) / s := by
  rw [absc, J s]
  field_simp
  <;> ring

theorem absc_lt {a s : ℝ} (ha : 0 ≤ a) (has : a < s) : absc a s < 1 := by
  have hs := ha.trans_lt has
  apply sub_pos.mp
  rw [absc_gap hs]
  exact div_pos (sub_pos.mpr (J_anti ha hs.le has)) hs

theorem aux_ivt {m s : ℝ} (hs : 0 < s) (hm : m < 1) (h : L s < m) :
    ∃ a, 0 < a ∧ a < s ∧ m = absc a s := by
  have hl : J s < X s - m * s := by
    unfold J
    linarith [mul_lt_mul_of_pos_right hm hs]
  have hr : X s - m * s < J 0 := by
    rw [J_zero, X]
    linarith [mul_lt_mul_of_pos_left h hs]
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' hs.le J_cont.continuousOn ⟨hl.le, hr.le⟩
  refine ⟨a, lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_, ?_⟩
  · rintro rfl
    exact hr.ne he.symm
  · rintro rfl
    exact hl.ne he
  · rw [absc, eq_div_iff hs.ne']
    linarith

end Tilt
end

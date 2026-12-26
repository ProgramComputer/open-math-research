import BInverse
import BBill

/-! Recover the source's integrated quantile from the exact bill distribution. -/
noncomputable section
namespace Card

variable {C T : ℝ} {f : Fn}
lemma bill_law (m : Market) (hc : 0 < C) (ht : 0 < T) (h : Law f) :
    BoundedLaw (billCDF m C T f) (T+C) := by
  refine ⟨⟨?_,?_⟩,(add_pos ht hc).le,?_,?_⟩
  · intro x y xy
    have := h.mono (min_le_min (le_refl (time m C T))
      (show (x-m.b*T)/C-1 ≤ (y-m.b*T)/C-1 by
        linarith [div_le_div_of_nonneg_right (show x-m.b*T ≤ y-m.b*T by linarith) hc.le]))
    unfold billCDF
    split <;> split <;> linarith [h.top (time m C T)]
  · intro x hx
    have hu : (x-m.b*T)/C-1 ≤ 0 := by
      have : (x-m.b*T)/C ≤ 1 := (div_le_iff₀ hc).mpr (by nlinarith [mul_pos m.bp ht])
      linarith
    unfold billCDF
    rw [h.zero _ (le_trans (min_le_right _ _) hu), ite_eq_right (show ¬T ≤ x by linarith),
      add_zero]
  · rw [← t_map m hc T,law_map m hc _ _ le_rfl,ite_eq_left (by linarith)]
    ring
  · intro z
    have a := h.mono (min_le_left (time m C T) ((z-m.b*T)/C-1))
    unfold billCDF
    split <;> linarith [h.top (time m C T)]

theorem quantile_eq (m : Market) (C T : ℝ) (f : Fn) (hc : 0 < C) (ht : 0 < T)
    (h : Law f) : risk m C T f = quantileRisk m C T f := by
  have hp := m.pp
  unfold risk quantileRisk
  dsimp only
  rw [(bill_law m hc ht h).tail_area (sub_nonneg.mpr m.pl) (by linarith)]
  field_simp
  ring

end Card

import LBounds

/-! Violate any proposed two-point estimate in any ball about the fixed center. -/
noncomputable section
namespace Sens

theorem resolution : Counterexample := by
  refine ⟨EV.utility, center, EV.admissible, by norm_num [Population,center], ?_⟩
  intro δ K hδ hK
  have hp : 0 < 20100*K := mul_pos (by norm_num) hK
  let bound : ℝ := min (1/100) (min (δ/200) (1/(20100*K)))
  have hb : 0 < bound := lt_min (by norm_num)
    (lt_min (div_pos hδ (by norm_num)) (one_div_pos.mpr hp))
  let t := bound/2
  have ht : 0 < t := half_pos hb
  have hw : t < bound := half_lt_self hb
  obtain ⟨h1,h2,h3⟩ := lt_min_iff.mp hw |>.imp_right (fun j => lt_min_iff.mp j)
  have hs : Small t := by unfold Small; rw [abs_of_pos ht]; exact h1.le
  have hr := closer hs
  have ha : Choice (9/100) := Or.inl rfl
  have hc : Choice (17/200) := Or.inr rfl
  obtain ⟨a,b,c⟩ := estimate hs
  have l : 200*|t| < δ := by rw [abs_of_pos ht]; linarith
  refine ⟨first t, second t, loads t, loads (ratio*t), _, _,
    (feasible ha hs).1,(feasible hc hr).1,lt_of_le_of_lt a l,lt_of_le_of_lt b l,
    family ha hs, family hc hr,?_⟩
  have small := mul_lt_mul_of_pos_right ((lt_div_iff₀ hp).mp h3) ht
  apply lt_trans _ (separation t ht)
  linarith only [small, mul_le_mul_of_nonneg_left c hK.le]

#print axioms Sens.resolution
end Sens

import KGDynamics

/-! The one-step bonus scales with the standard deviation of one posterior update. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section
namespace Bonus

variable {g : ℝ} {n : ℕ}

lemma kg_threshold (h : Discount g) (hn : 0 < n)
    (l : ℝ) (eq : g*(1/(1-g))*U (step n) (-l) = l) :
    IsBonus (fun t => W g t n) l := by
  have hm (t : ℕ) := mul_nonneg h.pos.le (a_pos h t)
  have hz (t : ℕ) : W g t n (-l) = 0 := by
    rw [w_eq g _ hn, max_eq_right]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (a_cap h t) h.pos.le) (u_nonneg (step n) (-l))
    linarith
  obtain ⟨b,hb,hiff⟩ := limiting_charge (fun t => W g t n)
    (fun t => by
      rw [funext (w_eq g t hn)]
      exact (good_U _).stop (hm t))
    (fun t x => by rw [w_eq g _ hn]; exact le_max_right _ _)
    (fun t x => by
      rw [w_eq g _ hn]
      exact (le_add_of_nonneg_right (mul_nonneg (hm t) (u_nonneg _ _))).trans
        (le_max_left _ _))
    (fun t x => by
      rw [w_eq g t hn, w_eq g (t+1) hn]
      exact max_le_max (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (a_grow h t) h.pos.le)
          (u_nonneg _ _))) le_rfl)
    ⟨l,hz⟩
  have hbl := (hiff l).mpr hz
  have hu (t : ℕ) : g * A g t * U (step n) (-l) ≤ b := by
    have he := (hiff b).mp le_rfl t
    rw [w_eq g t hn] at he
    have hle := (le_max_left _ _).trans he.le
    have hl := mul_le_mul_of_nonneg_left (u_mono (step n) (neg_le_neg hbl)) (hm t)
    linarith
  have ht : Tendsto (fun t => g*A g t*U (step n) (-l)) atTop (𝓝 l) := by
    simpa only [eq] using ((a_limit h).const_mul g).mul_const (U (step n) (-l))
  have he : b = l := le_antisymm hbl (le_of_tendsto ht (Eventually.of_forall hu))
  exact he ▸ hb

lemma kg_scaled (h : Discount g) (hn : 0 < n)
    (eq : g*(1/(1-g))*U 1 (-64) = 64)
    (s : ℝ) (hs : 0 ≤ s) (hv : s^2 = step n) :
    IsBonus (fun t => W g t n) (s*64) := by
  apply kg_threshold h hn
  rw [← mul_neg, scale (step n) s _ hs hv, mul_left_comm, eq]

end Bonus

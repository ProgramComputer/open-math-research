import RiskClaim

noncomputable section
open MeasureTheory
namespace Risky.Game
variable {n : ℕ} (G : Game n)

def price (i : Fin n) : ℝ := G.cost i / G.chance i

theorem intTest (i : Fin n) :
    Integrable (fun s => if s ≤ 1 then (1 : ℝ) else 0) (G.law i) := by
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_Iic (a := (1 : ℝ)))

theorem intSize (i : Fin n) : Integrable (fun s => min s 1) (G.law i) := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_id.min measurable_const).aestronglyMeasurable ?_
  filter_upwards [G.size_nonneg i] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hs zero_le_one)]
  exact min_le_right _ _

theorem chance_nn (i : Fin n) : 0 ≤ G.chance i := by
  apply integral_nonneg
  intro s
  change 0 ≤ if s ≤ 1 then (1 : ℝ) else 0
  split
  · exact zero_le_one
  · exact le_rfl

theorem cost_nn (i : Fin n) : 0 ≤ G.cost i := by
  apply integral_nonneg_of_ae
  filter_upwards [G.size_nonneg i] with s hs
  exact le_min hs zero_le_one

theorem price_nn (i : Fin n) : 0 ≤ G.price i :=
  div_nonneg (G.cost_nn i) (G.chance_nn i)

theorem price_le (i : Fin n) : G.price i * G.chance i ≤ G.cost i := by
  unfold price
  by_cases h : G.chance i = 0
  · rw [h, mul_zero]
    exact G.cost_nn i
  rw [div_mul_cancel₀ _ h]

theorem retention {A : Finset (Fin n)} {r : ℝ} {b : Fin n → ℝ}
    (h : G.Outcome A r b) (hr : r ≤ 1) (j : Fin n) :
    0 ≤ b j ∧ b j ≤ 1 ∧ (j ∈ A → b j ≤ G.chance j) := by
  induction h with
  | stop A r =>
    dsimp only
    by_cases hj : j ∈ A
    · rw [ite_eq_left hj]
      exact ⟨le_rfl, zero_le_one, fun _ => G.chance_nn j⟩
    rw [ite_eq_right hj]
    exact ⟨zero_le_one, le_rfl, fun h => absurd h hj⟩
  | take A r i _ b hb over _ ih =>
    have hbnd (s : ℝ) (hs : 0 ≤ s) :
        0 ≤ b s j ∧ b s j ≤ 1 ∧ (j ∈ A.erase i → b s j ≤ G.chance j) := by
      rcases le_or_gt s r with e | e
      · exact ih s hs e ((sub_le_self r hs).trans hr)
      rw [over s e]
      exact ⟨le_rfl, zero_le_one, fun _ => G.chance_nn j⟩
    refine ⟨integral_nonneg_of_ae ?_, ?_, ?_⟩
    · filter_upwards [G.size_nonneg i] with s hs
      exact (hbnd s hs).1
    · have eq : (∫ _ : ℝ, (1:ℝ) ∂G.law i) = 1 := by
        rw [integral_const, probReal_univ, one_smul]
      apply le_trans _ eq.le
      apply integral_mono_ae (hb j) (integrable_const _)
      filter_upwards [G.size_nonneg i] with s hs
      exact (hbnd s hs).2.1
    · intro hj
      by_cases e : j = i
      · subst j
        apply integral_mono_ae (hb i) (G.intTest i)
        filter_upwards [G.size_nonneg i] with s hs
        by_cases hs1 : s ≤ 1
        · rw [ite_eq_left hs1]
          exact (hbnd s hs).2.1
        rw [ite_eq_right hs1, over s (hr.trans_lt (lt_of_not_ge hs1))]
        exact le_rfl
      have eq : (∫ _ : ℝ, G.chance j ∂G.law i) = G.chance j := by
        rw [integral_const, probReal_univ, one_smul]
      apply le_trans _ eq.le
      apply integral_mono_ae (hb j) (integrable_const _)
      filter_upwards [G.size_nonneg i] with s hs
      exact (hbnd s hs).2.2 (Finset.mem_erase.mpr ⟨e, hj⟩)

end Risky.Game
end

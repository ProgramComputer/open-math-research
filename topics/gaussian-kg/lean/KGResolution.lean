import KGCompare
import KGThreshold

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace Bonus

lemma switch_pos {G₁ G₂ K m : ℝ} (h : G₁ - G₂ < m) :
    0 < shock 1 {z | G₁ < z + G₂ ∧ z + K < m + K} := by
  rw [shock_eq (by decide : 0 < 1)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioo (G₁-G₂) m) ?_)
  · apply pos_iff_ne_zero.mpr
    intro he
    have hz := gaussianReal_absolutelyContinuous' 0 (show step 1 ≠ 0 by norm_num [step]) he
    rw [Real.volume_Ioo] at hz
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' hz
  · exact fun z hz => ⟨sub_lt_iff_lt_add.mp hz.1, add_lt_add_of_lt_of_le hz.2 le_rfl⟩

theorem resolution : Claim := by
  obtain ⟨g,h,eq,hp⟩ := select_discount
  obtain ⟨G₁,h₁,hf₁⟩ := gi_exists h (n := 1) (by decide)
  obtain ⟨G₂,h₂,hf₂⟩ := gi_exists h (n := 2) (by decide)
  have hu : G₁ ≤ 64 := by
    apply (hf₁ 64).mpr
    apply upper_stop h (by decide)
    simpa using eq.le
  have hl := lower_gi h eq hp hf₂
  let s := Real.sqrt (1/2)
  let t := Real.sqrt (1/6)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hv : s^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hw : t^2 = 1/6 := Real.sq_sqrt (by norm_num)
  have hk₁ := kg_scaled h (by decide : 0 < 1) eq s hs (by norm_num [step,hv])
  have hk₂ := kg_scaled h (by decide : 0 < 2) eq t ht (by norm_num [step,hw])
  have hd : G₁ - G₂ < 2388/125 := by linarith
  refine ⟨g,G₁,G₂,s*64,t*64,2388/125,h.pos,h.lt,h₁,h₂,hk₁,hk₂,by norm_num,
    hd,?_,switch_pos hd⟩
  have h₃ : 707/1000 < s := by nlinarith
  have h₄ : t < 817/2000 := by nlinarith
  linarith

#print axioms Bonus.resolution
end Bonus

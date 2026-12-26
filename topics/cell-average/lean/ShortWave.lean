import FiveSix

noncomputable section
namespace CellAverage

variable {n : ℕ} {K : ℝ} {f : RowFn}

theorem sixth_sign (hf : RowDegree n f) (h : waveOde K f)
    (e : rowVal f 0 = 1) (hk : 54 ≤ K) : 0 ≤ f (entry 6) := by
  have a (i : ℕ) (hi : i ≤ 6) : 0 ≤ (-1:ℝ)^i * f (entry i) := by
    induction i with
    | zero => simp [at_zero e]
    | succ i ih =>
      have ix : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
      have il : (0:ℝ) ≤ i := Nat.cast_nonneg _
      have z : 0 ≤ 1-(i:ℝ)*(i+3)/K := sub_nonneg.mpr ((div_le_one (by linarith : 0<K)).mpr
        (le_trans (mul_le_mul ix (by linarith : (i:ℝ)+3 ≤ 8) (by positivity) (by norm_num)) (by linarith)))
      rw [taylor_coeff hf h, pow_succ]
      rw [show (-1:ℝ)^i * -1 * (-(1-(i:ℝ)*(i+3)/K) * f (entry i) / ((i+1:ℝ)*(i+2))) =
          (1-(i:ℝ)*(i+3)/K) * ((-1:ℝ)^i*f (entry i)) / ((i+1:ℝ)*(i+2)) by ring]
      exact div_nonneg (mul_nonneg z (ih (by omega))) (by positivity)
  have z := a 6 le_rfl;norm_num at z;exact z

theorem short_wave (hf : RowDegree n f) (h : waveOde K f) (e : rowVal f 0 = 1)
    (hk : 54 ≤ K) :
    (∀ v, 0 ≤ v → v ≤ 6 → segmentSum (slopeTerm f v) 6 ≤ 0) ∧
    -(3:ℝ)/20 ≤ segmentSum (valueTerm f 6) 5 ∧
    segmentSum (valueTerm f 6) 6 ≤ 0 ∧
    -(1:ℝ)/40 ≤ segmentSum (slopeTerm f 6) 5 := by
  have k : 0 < K := by linarith
  have g : 0 ≤ 1/K := by positivity
  have gh : 0 ≤ 1-54*(1/K) := by field_simp;linarith
  obtain ⟨_,a,b,c⟩ := fixed_sums hf h e 6
  refine ⟨fun v lo hi => ?_,?_,?_,?_⟩
  · linarith only [(fixed_sums hf h e v).1,lastSlope_pos g gh lo (sub_nonneg.mpr hi)]
  · linarith only [a,minWave_pos g gh]
  · linarith only [b,maxWave_pos g gh]
  · linarith only [c,minSlope_pos g gh]

end CellAverage

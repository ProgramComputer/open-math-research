import ShortWave

noncomputable section
namespace CellAverage
variable {n : ℕ} {f : RowFn}

theorem from_six (u : ℕ → ℝ) (hn : 6 ≤ n) (h : 0 ≤ u 6)
    (step : ∀ i, 6 ≤ i → i < n → ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ u (i+1) = -(z*u i)) :
    segmentSum u 5 ≤ segmentSum u n ∧ segmentSum u n ≤ segmentSum u 6 := by
  have e : segmentSum u 5 ≤ segmentSum u 6 := by
    rw [show (6:ℕ) = 5+1 from rfl,segment_next u 5]
    exact le_add_of_nonneg_right h
  refine preserve_interval u hn ?_ step
  intro i h1 h2
  rcases (show i=5 ∨ i=6 by omega) with rfl | rfl
  · exact ⟨le_rfl,e⟩
  exact ⟨e,le_rfl⟩

theorem large_size (hn : 6 ≤ n) : 54 ≤ waveSize n := by
  have e : (6:ℝ) ≤ n := by exact_mod_cast hn
  unfold waveSize
  nlinarith

theorem full_wave (hf : RowDegree n f) (h : waveOde (waveSize n) f)
    (e : rowVal f 0 = 1) (hn : 6 ≤ n) :
    (∀ v, 0 ≤ v → v ≤ 6 → rowVal (diffRow f) v ≤ 0) ∧
    -(3:ℝ)/20 ≤ rowVal f 6 ∧ rowVal f 6 ≤ 0 ∧ -(1:ℝ)/40 ≤ rowVal (diffRow f) 6 := by
  have hk := large_size hn
  have z := sixth_sign hf h e hk
  obtain ⟨s,a,b,c⟩ := short_wave hf h e hk
  have der (v : ℝ) (lo : 0 ≤ v) (hi : v ≤ 6) :
      segmentSum (slopeTerm f v) 5 ≤ rowVal (diffRow f) v ∧
      rowVal (diffRow f) v ≤ segmentSum (slopeTerm f v) 6 := by
    have t := from_six _ hn (show 0 ≤ slopeTerm f v 6 by unfold slopeTerm; positivity)
      (slope_factor hf h lo hi)
    have r : segmentSum (slopeTerm f v) n = rowVal (diffRow f) v :=
      row_expand hf (fun i => (i:ℝ)*v^(i-1))
    rw [r] at t
    exact t
  have ok : (0:ℝ) ≤ 6 := by norm_num
  have t := from_six _ hn (show 0 ≤ valueTerm f 6 6 by unfold valueTerm; positivity)
    (value_factor hf h ok le_rfl)
  have r : segmentSum (valueTerm f 6) n = rowVal f 6 := row_expand hf (fun i => (6:ℝ)^i)
  rw [r] at t
  exact ⟨fun v lo hi => (der v lo hi).2.trans (s v lo hi),a.trans t.1,
    t.2.trans b,c.trans (der 6 ok le_rfl).1⟩

end CellAverage

import WaveEnergy
import WaveInterval

noncomputable section
namespace CellAverage

theorem wave_limit {n : ℕ} (hn : 6 ≤ n) {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ waveSize n/2) :
    -(1:ℝ)/6 ≤ rowVal (wavePoly n) v := by
  have k := large_size hn
  have pk : 0 < waveSize n := by linarith
  have hf := wave_degree n
  have h := scaled_ode (l:=n) (by omega)
  obtain ⟨s,a,b,c⟩ := full_wave hf h (wave_zero n) hn
  rcases le_total v 6 with lt | gt
  · have r := hf.decreasing lt (fun t l u => s t (lo.trans l) u)
    linarith only [r,a]
  have e := (energy_degree _ hf).decreasing gt (fun t l u => by
    have m : 0 ≤ 1-2*t/waveSize n :=
      sub_nonneg.mpr ((div_le_one pk).mpr (by linarith only [u,hi]))
    rw [energy_diff hf h]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) m)
      (sq_nonneg _))
  rw [energy_value _ hf, energy_value _ hf] at e
  have d := s 6 (by norm_num) le_rfl
  have ev := mul_nonneg (mul_nonneg lo (sub_nonneg.mpr ((div_le_one pk).mpr
    (show v ≤ waveSize n by linarith)))) (sq_nonneg (rowVal (diffRow (wavePoly n)) v))
  have m := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 6) pk.le)
    (sq_nonneg (rowVal (diffRow (wavePoly n)) 6))
  have v1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a) b
  have v2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr c) d
  linarith only [a,c,v1,v2,e,ev,m,sq_nonneg (rowVal (wavePoly n) v + 1/6)]

theorem wave_nonnegative_arg {n : ℕ} (hn : 6 ≤ n) {y : ℝ} (lo : 0 ≤ y) (hi : y ≤ 1) :
    -(1:ℝ)/6 ≤ rowVal (legD n) y / capacity n := by
  have hk : 0 < waveSize n := lt_of_lt_of_le (by norm_num) (large_size hn)
  let v := waveSize n*(1-y)/2
  have a : 0 ≤ v := div_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hi)) (by norm_num)
  have b : v ≤ waveSize n/2 := by unfold v; nlinarith
  have t := wave_limit hn a b
  have e : 1+-2/waveSize n*v=y := by unfold v;field_simp;ring
  rw [wave_value,e,one_div,inv_mul_eq_div] at t
  exact t

end CellAverage

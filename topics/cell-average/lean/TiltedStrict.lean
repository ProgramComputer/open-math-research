import LegStrict
import WaveResult

noncomputable section
namespace CellAverage

theorem der_upper {n : ℕ} (hn : 0 < n) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    rowVal (legD n) x ≤ capacity n := by
  let K := waveSize n
  have pk : 0 < K := by unfold K waveSize;positivity
  let v := K*(1-x)/2
  have a : 0 ≤ v := div_nonneg (mul_nonneg pk.le (sub_nonneg.mpr hi)) (by norm_num)
  have b : v ≤ K/2 := by unfold v; nlinarith
  have hf := wave_degree n
  have h := scaled_ode hn
  have e := (energy_degree K hf).decreasing a (fun t _ u => by
    have m : 0 ≤ 1-2*t/K := sub_nonneg.mpr ((div_le_one pk).mpr (by linarith only [u,b]))
    rw [energy_diff hf h]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) m)
      (sq_nonneg _))
  rw [energy_value _ hf,energy_value _ hf,wave_zero] at e
  have d := mul_nonneg (mul_nonneg a (sub_nonneg.mpr ((div_le_one pk).mpr
    (show v ≤ K by linarith)))) (sq_nonneg (rowVal (diffRow (wavePoly n)) v))
  have z : rowVal (wavePoly n) v ≤ 1 := by linarith only [d,e,sq_nonneg (rowVal (wavePoly n) v-1)]
  have s : 1+-2/K*v=x := by unfold v;field_simp;ring
  rw [wave_value,s,one_div,inv_mul_eq_div] at z
  exact (div_le_one (capacity_pos n)).mp z

theorem tilted_strict {n : ℕ} (hn : 0 < n) (even : n%2=0)
    {c x : ℝ} (hc : 0 ≤ c) (h : c*capacity n < 1) (hx : |x| < 1) :
    rowVal (tilted n c) x < 1 := by
  have eq : rowVal (legendre n) x = rowVal (legendre n) |x| := by
    apply leg_parity
    intro i e
    have a : Even i := Nat.even_iff.mpr (e.trans even)
    simp [a.pow_abs]
  change (1-c*capacity n)*rowVal (legendre n) x+c*rowVal (legD n) x < 1
  rw [eq,wave_abs even]
  have a := mul_lt_mul_of_pos_left (leg_strict hn (abs_nonneg x) hx) (sub_pos.mpr h)
  have b := mul_le_mul_of_nonneg_left (der_upper hn (abs_nonneg x) hx.le) hc
  linarith only [a,b]

end CellAverage

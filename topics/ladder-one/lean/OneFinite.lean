import OneScalar
namespace OneLadder
noncomputable section
theorem finite_delta_0 (x : ℝ) (hl : (2:ℝ)/3 ≤ x) (hr : x ≤ 1) : 0 < delta 0 x := by
  have hL : 0 ≤ 3*x-2 := by linarith
  have hR : 0 ≤ 1-x := by linarith
  have h : (1000:ℝ) * delta 0 x = 1 + 997*(1-x)^1 + 999*(3*x-2)^1 := by
    norm_num [delta,q] <;> ring
  have hp : 0 < (1000:ℝ) * delta 0 x := by rw [h]; positivity
  exact pos_of_mul_pos_right hp (by norm_num)

theorem finite_delta_1 (x : ℝ) (hl : (1:ℝ)/4 ≤ x) (hr : x ≤ 1) : 0 < delta 1 x := by
  have hL : 0 ≤ 4*x-1 := by linarith
  have hR : 0 ≤ 1-x := by linarith
  have h : (3000:ℝ) * delta 1 x = 3 + 3328*(1-x)^2 + 664*(4*x-1)^1*(1-x)^1 + 333*(4*x-1)^2 := by
    norm_num [delta,q] <;> ring
  have hp : 0 < (3000:ℝ) * delta 1 x := by rw [h]; positivity
  exact pos_of_mul_pos_right hp (by norm_num)

theorem finite_delta_2 (x : ℝ) (hl : (1:ℝ)/4 ≤ x) (hr : x ≤ 1) : 0 < delta 2 x := by
  have hL : 0 ≤ 4*x-1 := by linarith
  have hR : 0 ≤ 1-x := by linarith
  have h : (27000:ℝ) * delta 2 x = 27 + 17936*(1-x)^3 + 65952*(4*x-1)^1*(1-x)^2 + 23988*(4*x-1)^2*(1-x)^1 + 2999*(4*x-1)^3 := by
    norm_num [delta,q] <;> ring
  have hp : 0 < (27000:ℝ) * delta 2 x := by rw [h]; positivity
  exact pos_of_mul_pos_right hp (by norm_num)

theorem finite_delta_3 (x : ℝ) (hl : (1:ℝ)/8 ≤ x) (hr : x ≤ 1) : 0 < delta 3 x := by
  have hL : 0 ≤ 8*x-1 := by linarith
  have hR : 0 ≤ 1-x := by linarith
  have h : (2401000:ℝ) * delta 3 x = 2401 + 2765904*(1-x)^4 + 815952*(8*x-1)^1*(1-x)^3 + 533616*(8*x-1)^2*(1-x)^2 + 89968*(8*x-1)^3*(1-x)^1 + 4999*(8*x-1)^4 := by
    norm_num [delta,q] <;> ring
  have hp : 0 < (2401000:ℝ) * delta 3 x := by rw [h]; positivity
  exact pos_of_mul_pos_right hp (by norm_num)

theorem finite_delta_4 (x : ℝ) (hl : (1:ℝ)/8 ≤ x) (hr : x ≤ 1) : 0 < delta 4 x := by
  have hL : 0 ≤ 8*x-1 := by linarith
  have hR : 0 ≤ 1-x := by linarith
  have h : (16807000:ℝ) * delta 4 x = 16807 + 9377232*(1-x)^5 + 37677520*(8*x-1)^1*(1-x)^4 + 13762880*(8*x-1)^2*(1-x)^3 + 2511360*(8*x-1)^3*(1-x)^2 + 233960*(8*x-1)^4*(1-x)^1 + 8999*(8*x-1)^5 := by
    norm_num [delta,q] <;> ring
  have hp : 0 < (16807000:ℝ) * delta 4 x := by rw [h]; positivity
  exact pos_of_mul_pos_right hp (by norm_num)

theorem finite_delta_5 (x : ℝ) (hl : (1:ℝ)/20 ≤ x) (hr : x ≤ 1) : 0 < delta 5 x := by
  have hL : 0 ≤ 20*x-1 := by linarith
  have hR : 0 ≤ 1-x := by linarith
  have h : (47045881000:ℝ) * delta 5 x = 47045881 + 56603802000*(1-x)^6 + 14943402000*(20*x-1)^1*(1-x)^5 + 6051730000*(20*x-1)^2*(1-x)^4 + 757102000*(20*x-1)^3*(1-x)^3 + 45146000*(20*x-1)^4*(1-x)^2 + 1355880*(20*x-1)^5*(1-x)^1 + 16999*(20*x-1)^6 := by
    norm_num [delta,q] <;> ring
  have hp : 0 < (47045881000:ℝ) * delta 5 x := by rw [h]; positivity
  exact pos_of_mul_pos_right hp (by norm_num)

theorem finite_delta_6 (x : ℝ) (hl : (1:ℝ)/20 ≤ x) (hr : x ≤ 1) : 0 < delta 6 x := by
  have hL : 0 ≤ 20*x-1 := by linarith
  have hR : 0 ≤ 1-x := by linarith
  have h : (893871739000:ℝ) * delta 6 x = 893871739 + 24720562000*(1-x)^7 + 1164477842000*(20*x-1)^1*(1-x)^6 + 278362092000*(20*x-1)^2*(1-x)^5 + 35992828000*(20*x-1)^3*(1-x)^4 + 2741688000*(20*x-1)^4*(1-x)^3 + 122223600*(20*x-1)^5*(1-x)^2 + 2971860*(20*x-1)^6*(1-x)^1 + 30999*(20*x-1)^7 := by
    norm_num [delta,q] <;> ring
  have hp : 0 < (893871739000:ℝ) * delta 6 x := by rw [h]; positivity
  exact pos_of_mul_pos_right hp (by norm_num)

theorem finite_delta_7 (x : ℝ) (hl : (1:ℝ)/20 ≤ x) (hr : x ≤ 1) : 0 < delta 7 x := by
  have hL : 0 ≤ 20*x-1 := by linarith
  have hR : 0 ≤ 1-x := by linarith
  have h : (16983563041000:ℝ) * delta 7 x = 16983563041 + 33000022122000*(1-x)^8 + 24538422682000*(20*x-1)^1*(1-x)^7 + 10049894774000*(20*x-1)^2*(1-x)^6 + 1695240314000*(20*x-1)^3*(1-x)^5 + 159149786000*(20*x-1)^4*(1-x)^4 + 9140110000*(20*x-1)^5*(1-x)^3 + 322304800*(20*x-1)^6*(1-x)^2 + 6459840*(20*x-1)^7*(1-x)^1 + 56999*(20*x-1)^8 := by
    norm_num [delta,q] <;> ring
  have hp : 0 < (16983563041000:ℝ) * delta 7 x := by rw [h]; positivity
  exact pos_of_mul_pos_right hp (by norm_num)

end
end OneLadder

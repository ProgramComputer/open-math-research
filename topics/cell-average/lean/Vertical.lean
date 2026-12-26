import VerticalTest
import VLower
import VWeight
import Sides

noncomputable section
namespace CellAverage

theorem vRight (hw : WaveBound) {n : ℕ} (hn : 0 < n)
    {u : ℝ} (lo : 0 < u) (hi : u < 1) {q : Poly} (hq : BlockRoot n u q)
    (norm : val q 1 1 = 1) {y : ℝ} (hy : |y| ≤ 1) :
    0 < val q 1 y ∧ (n%2 = 1 → 1/16 < val q 1 y) := by
  let c := (1+u)*blockRate n u
  let d := (1-u)*blockRate n u
  have a := blockRate_positive n lo hi.le
  have hc : 0 < c := mul_pos (by positivity) a
  have hd : 0 < d := mul_pos (sub_pos.mpr hi) a
  have dc : d ≤ c := mul_le_mul_of_nonneg_right (by linarith only [lo]) a.le
  obtain ⟨pc,pd⟩ := block_strict n lo hi
  obtain ⟨pos,total,repr⟩ := via_sides n hn u lo hi
  rw [repr q hq norm y]
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with e|e
  · have hm : 0 < n/2 := by omega
    have z : n = 2*(n/2) := by omega
    have bound : 0 < sideWeight n c d 0 - (1-sideWeight n c d 0)/6 -
        sideWeight n c d 1/12 := by
      have eq : sideWeight n c d = sideWeight (2*(n/2)) c d := congrArg (fun k => sideWeight k c d) z
      rw [eq]
      apply vEvenWeight hm hd dc
      · rw [← z]
        exact pc
      rw [← eq]
      exact total
    exact ⟨bound.trans_le (vSixth hw hy hm pos total),by omega⟩
  let m := n/2+1
  have hm : 0 < m := Nat.succ_pos _
  have z : n = 2*m-1 := by unfold m; omega
  have eq : sideWeight n c d = sideWeight (2*m-1) c d := congrArg (fun k => sideWeight k c d) z
  have bound : 1/4 < sideWeight n c d 0 := by
    rw [eq]
    apply vOddWeight hm hc hd
    · rw [← z]
      exact pc
    · rw [← z]
      exact pd
    rw [← eq]
    exact total
  have zq : 1/16 < sideWeight n c d 0 - (1-sideWeight n c d 0)/4 := by
    linarith only [bound]
  have gt := zq.trans_le (vQuarter hw hy pos total)
  exact ⟨lt_trans (by norm_num) gt,fun _ => gt⟩

theorem BlockRoot.left_side {n : ℕ} {u y : ℝ} {q : Poly} (hq : BlockRoot n u q) :
    val q (-1) y = (-1)^n * val q 1 y := by
  unfold val
  rw [← hq.degree.scale]
  apply hq.block.congr hq.degree
  intro i j e _
  rw [neg_one_pow_eq_pow_mod_two i,e,← neg_one_pow_eq_pow_mod_two,one_pow,one_mul]

theorem via_vertical (hw : WaveBound) : VerticalTest := by
  intro n hn u lo hi q hq norm y hy
  obtain ⟨right,odd⟩ := vRight hw hn lo hi hq norm hy
  refine ⟨right,odd,?_⟩
  intro x hx hzero
  apply lt_of_le_of_ne hx
  intro he
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
  · exact right.ne' hzero
  rw [hq.left_side] at hzero
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) right.ne' hzero

#print axioms via_vertical
end CellAverage

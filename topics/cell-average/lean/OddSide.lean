import OddLoss
import VSum
import WaveResult

noncomputable section
namespace CellAverage
open Finset

theorem odd_side : OddSideTest := by
  intro n odd c d hd dc pc x y hx hy
  have hc := hd.trans dc
  have pd := (mul_lt_mul_of_pos_right dc (capacity_pos n)).trans pc
  have s := (via_v_sum n d c hd hc pd pc (n/2+1) (by omega)).2 (by omega)
  rw [Nat.add_sub_cancel] at s
  have z : (∑ t ∈ range (n/2), sideWeight n d c (t+1) * (1-sideWave (2*(t+1)) x)) ≤
      (∑ t ∈ range (n/2), sideWeight n d c (t+1)) * (5/4) := by
    rw [sum_mul]
    apply sum_le_sum
    intro t ht
    rw [mem_range] at ht
    have p := sideWeight_pos hd hc pd pc (show 2*(t+1) ≤ n by omega)
    apply mul_le_mul_of_nonneg_left _ p.le
    have w := sideWave_quarter wave_bound (show 0 < t+1 by omega) hx
    linarith only [w]
  rw [odd_loss odd c d x hy]
  linarith only [z,s]

#print axioms odd_side
end CellAverage

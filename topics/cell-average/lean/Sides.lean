import SideSum
import SideFraction
import QKernel

noncomputable section
namespace CellAverage

theorem via_sides : SidesTest := by
  intro n hn u lo hi c d
  obtain ⟨_,corner,formula⟩ := via_q_kernel n hn u lo hi
  have ha := blockRate_positive n lo hi.le
  have hc : 0 < c := mul_pos (by positivity) ha
  have hd : 0 < d := mul_pos (sub_pos.mpr hi) ha
  obtain ⟨pc,pd⟩ := block_strict n lo hi
  refine ⟨fun _ hj => sideWeight_pos hc hd pc pd (by omega),?_,?_⟩
  · rw [qKernel_side] at corner
    simpa only [sideWave_one,mul_one] using corner
  intro q h norm y
  rw [formula q h norm]
  exact qKernel_side n c d y

#print axioms via_sides
end CellAverage

import VFormula

noncomputable section
namespace CellAverage
open Finset

/-- Sum the strict pointwise bounds. At both endpoints one of the two
arguments vanishes, leaving only the increment of the straight line. -/
theorem vTelescope {m : ℕ} {w : ℕ → ℝ} {K : ℝ} (k : ℝ) (s : ℝ → ℝ → ℝ)
    (hm : 2 ≤ m) (step : ∀ j : ℕ, 0 < j → j < m →
      let i := m-j
      w j < K * (vH k s ((m:ℝ)-1) i ((j:ℝ)-1) - vH k s ((m:ℝ)-1) ((i:ℝ)-1) j)) :
    (∑ t ∈ range (m-1), w (t+1)) < K := by
  let h := (m:ℝ)-1
  have pos : 0 < h := by
    have z : (2:ℝ) ≤ m := by exact_mod_cast hm
    unfold h
    linarith only [z]
  let f (t : ℕ) := vH k s h (h-t) t
  have lo : f 0 = 1 := by simp [f,vH,div_self pos.ne']
  have hi : f (m-1) = 0 := by
    have em : ((m-1:ℕ):ℝ) = h := by unfold h; rw [Nat.cast_sub (by omega)]; simp
    simp [f,em,vH]
  calc
    _ < ∑ t ∈ range (m-1), K*(f t-f (t+1)) := by
      apply sum_lt_sum_of_nonempty ⟨0,mem_range.mpr (by omega)⟩
      intro t ht
      rw [mem_range] at ht
      have e : ((m-(t+1):ℕ):ℝ) = h-t := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        unfold h
        ring
      have z := step (t+1) (by omega) (by omega)
      dsimp only at z
      rw [e,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at z
      unfold f
      rw [Nat.cast_add,Nat.cast_one,← sub_sub]
      exact z
    _ = K := by rw [← mul_sum,sum_range_sub',lo,hi,sub_zero,mul_one]

end CellAverage

import Sliding
import Windows

noncomputable section
namespace Mixing
open Finset

def Wcost (a b : ℝ) (k : ℕ) (w : Policy) (i : ℕ) :=
  costW a b k (count w i k)

variable {a b t : ℝ}

lemma adjacent_counts (ht : 0 ≤ t) (ht' : t ≤ 1) (k : ℕ) :
    ∃ j ≤ k, ∀ i, count (mech t) i (k+1) = j ∨ count (mech t) i (k+1) = j+1 := by
  let n := k+1
  let s := ⌊(n : ℝ)*t⌋₊
  refine ⟨min s k, min_le_right _ _, fun i => ?_⟩
  have h := count_le (mech t) i n
  have h1 := abs_lt.mp (mech_counts ht ht' i n)
  have h2 := floor_error ht n
  have hl : s ≤ count (mech t) i n := by
    have hh : (s : ℝ) < (count (mech t) i n : ℝ) + 1 := by unfold s; linarith
    have hh' : s < count (mech t) i n + 1 := by exact_mod_cast hh
    omega
  have hu : count (mech t) i n < s+2 := by
    have hh : (count (mech t) i n : ℝ) < (s : ℝ) + 2 := by unfold s; linarith
    exact_mod_cast hh
  change count (mech t) i n = _ ∨ count (mech t) i n = _
  omega

lemma window_touch (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (k : ℕ) :
    Touch t (fun w n => -acc (Wcost a b (k+1) w) n) 0 := by
  obtain ⟨j, hj, hc⟩ := adjacent_counts ht ht' k
  apply reduce_touch (slide_touch ht ht' (k+1) (-difW a b k j)
    (j*difW a b k j-costW a b (k+1) j))
  · intro w n
    rw [← acc_neg]
    apply acc_mono
    intro i
    unfold Wcost slide
    linarith [chord ha hb hj (count_le w i (k+1))]
  · intro n
    rw [← acc_neg]
    apply congrArg (fun f => acc f n)
    funext i
    unfold Wcost slide
    rcases hc i with h|h
    · rw [h]; ring
    · rw [h, costW_step a b hj, Nat.cast_succ]; ring

end Mixing
end

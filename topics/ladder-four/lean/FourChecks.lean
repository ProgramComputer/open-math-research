import Mathlib.Tactic.IntervalCases
import FourPatches
import FourBoundary
namespace Four.Packed
open Ladder
set_option maxRecDepth 64000
set_option maxHeartbeats 65000000
def small (n : ℕ) : Patch := ⟨256,1,0,1,([2,7,14,20,27,33,38] : List ℤ)[n]!,1,[],[]⟩
theorem small_checks : allOn 0 7 (fun n => (small n).testD n) = true := by decide +kernel

theorem early {f : ℕ → ℝ} {x : ℝ} (hf : Rows x f) (hx : 0 < x)
    (n : ℕ) (hn : n < 7) (hb : x ≤ bound (n+1)) : 0 < D f n := by
  have h : (small n).Valid x := by
    have eq : ((small n).hi : ℝ) = bound (n+1) := by
      interval_cases n <;> norm_num [small, bound]
    constructor
    · exact .inl rfl
    · exact ⟨by decide,by decide⟩
    · change ((0:ℤ):ℝ) < x*(↑(1:ℤ) : ℝ)
      simpa using hx
    · rw [eq]
      simpa [small] using hb
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · simp [Patch.r,small,ev]
    · simp [Patch.s,small,ev]
  have e := Patch.initialPos hf h n (allOn_ok small_checks n (by omega) hn)
  rwa [if_pos (by omega : n < 7+2*(small n).k)] at e

theorem D₁ : allOn 7 (107*p₁.k) p₁.testD = true := by decide +kernel
theorem D₂ : allOn 7 (107*p₂.k) p₂.testD = true := by decide +kernel
theorem D₃ : allOn 7 (107*p₃.k) p₃.testD = true := by decide +kernel
theorem D₄ : allOn 7 (107*p₄.k) p₄.testD = true := by decide +kernel
end Four.Packed

import FiveResidual
import Mathlib.Tactic.IntervalCases
import FivePatches
import FiveBoundary
namespace Five.Packed
open Ladder
set_option maxRecDepth 64000
set_option maxHeartbeats 65000000
def small (n : ℕ) (upper : Bool) : Patch :=
  let mid := ([2,7,13,19,21,17,24] : List ℤ)[n]!
  let top := ([2,7,13,19,26,32,37] : List ℤ)[n]!
  if upper then ⟨256,1,mid,1,top,1,[],[]⟩ else ⟨256,1,0,1,mid,1,[],[]⟩

theorem small_checks (b : Bool) : allOn 0 7 (fun n => (small n b).testD n) = true := by
  cases b <;> decide +kernel

theorem early {f : ℕ → ℝ} {x : ℝ} (hf : Rows x f) (hx : 0 < x)
    (n : ℕ) (hn : n < 7) (hb : x ≤ bound (n+1)) : 0 < D f n := by
  have eq : ((small n true).hi : ℝ) = bound (n+1) := by
    interval_cases n <;> norm_num [small, bound]
  suffices ∃ b, (small n b).Valid x by
    obtain ⟨b,h⟩ := this
    have e := Patch.initialPos hf h n (allOn_ok (small_checks b) n (by omega) hn)
    rwa [if_pos (by omega : n < 7+2*(small n b).k)] at e
  rw [← eq] at hb
  by_cases h : x ≤ ((small n false).hi : ℝ)
  · refine ⟨false, ?_⟩
    constructor <;> simp [small, Patch.r, Patch.s, ev] at h ⊢ <;> assumption
  · refine ⟨true, ?_⟩
    have hl := lt_of_not_ge h
    constructor <;> simp [small, Patch.r, Patch.s, ev] at hl hb ⊢ <;> assumption

theorem D₁ : allOn 7 (212*p₁.k) p₁.testD = true := by decide +kernel
theorem D₂ : allOn 7 (212*p₂.k) p₂.testD = true := by decide +kernel
theorem D₃ : allOn 7 (212*p₃.k) p₃.testD = true := by decide +kernel
theorem D₄ : allOn 7 (212*p₄.k) p₄.testD = true := by decide +kernel
end Five.Packed

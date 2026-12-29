import OpenClaim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Use scaled affine functions to account for the excess reward.
The first nine correspond to the phases of the candidate period.
The last two ensure the Bellman inequality also holds near the endpoints. -/
noncomputable section
namespace Machine
open Rule

inductive Face where
  | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | low | high
open Face

def scale : ℝ := 269919150
def charge : ℝ := 92709250

def line : Face → ℝ → ℝ
  | p0, x => 773253750 * x
  | p1, x => 629168250 * x + 92709250
  | p2, x => 449061375 * x + 185418500
  | p3, x => 641516250 * x + 85672875
  | p4, x => 464496375 * x + 178382125
  | p5, x => 663566250 * x + 72021500
  | p6, x => 492058875 * x + 164730750
  | p7, x => 702941250 * x + 46557625
  | p8, x => 541277625 * x + 139266875
  | low, x => 269919150 * x + 257075390
  | high, x => 917725110 * x - 101129952

theorem scale_pos : 0 < scale := by unfold scale; norm_num
theorem ratio : charge = scale * gain := by unfold charge scale gain; norm_num

theorem valid (p : Policy) {x : ℝ} (h : 0 ≤ x) (u : x ≤ 1) (n : ℕ) :
    0 ≤ good p x n ∧ good p x n ≤ 1 := by
  induction n with
  | zero => exact ⟨h,u⟩
  | succ n ih =>
    rw [good]
    cases p n <;> simp only [step,fromGood,fromBad] <;>
      constructor <;> linarith only [ih.1,ih.2]

theorem bounded (j : Face) {x : ℝ} (h : 0 ≤ x) (u : x ≤ 1) :
    -scale ≤ line j x ∧ line j x ≤ 4 * scale := by
  cases j <;> simp only [line,scale] <;> constructor <;> linarith only [h,u]

/-- A bound for each of the eleven faces is a bound for their maximum. -/
def Safe (x y : ℝ) : Prop := ∀ j, y + line j x ≤ 4 * scale

end Machine
end

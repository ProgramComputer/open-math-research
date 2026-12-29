import Bellman

noncomputable section
namespace Machine
open Rule Face

def phase : ℕ → Face
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5
  | 6 => p6
  | 7 => p7
  | _ => p8

/- Following the specified period gives an exact potential difference
even when the initial law differs from the stationary one. -/
set_option maxHeartbeats 800000 in
theorem identity (n : ℕ) (x : ℝ) :
    scale * reward (cycle n) x - charge +
      line (phase ((n+1) % 9)) (step (cycle n) x) = line (phase (n % 9)) x := by
  have z : (n+1) % 9 = (n % 9 + 1) % 9 := by omega
  rw [z]
  have b : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
      n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases b with h|h|h|h|h|h|h|h|h <;>
    simp [cycle,h,phase,line,step,fromBad,fromGood,reward,scale,charge] <;> ring

theorem telescope (x : ℝ) (n : ℕ) :
    excess cycle x n + line (phase (n % 9)) (good cycle x n) = line p0 x := by
  induction n with
  | zero => simp [excess,total,good,phase]
  | succ n ih =>
    rw [add_step,good]
    linarith only [ih,identity n (good cycle x n)]

theorem lower_cycle {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    (n : ℝ) * gain - 5 ≤ total cycle x n := by
  have h := telescope x n
  rw [excess,ratio] at h
  obtain ⟨a,b⟩ := valid cycle hx hu n
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [h,(bounded p0 hx hu).1,(bounded (phase (n % 9)) a b).2]

end Machine
end

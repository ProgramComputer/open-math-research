import Lines

noncomputable section
namespace Machine
open Face Rule Finset

/-! The listed faces before each decision suffice to dominate the
specified face afterwards. Each case is an affine inequality. -/

set_option maxHeartbeats 1600000 in
theorem Safe.work {x y : ℝ} (h : Safe x y) (hu : x ≤ 1) :
    Safe (step Rule.work x) (y + scale * reward Rule.work x - charge) := by
  intro j
  cases j
  case p0 =>
    have hp0 := h p0
    have hhigh := h high
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp0 hhigh ⊢
    linarith only [hp0,hhigh]
  case p1 =>
    have hp0 := h p0
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp0 ⊢
    linarith only [hp0]
  case p2 =>
    have hp1 := h p1
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp1 ⊢
    linarith only [hp1]
  case p3 =>
    have hp0 := h p0
    have hhigh := h high
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp0 hhigh ⊢
    linarith only [hp0,hhigh]
  case p4 =>
    have hp3 := h p3
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp3 ⊢
    linarith only [hp3]
  case p5 =>
    have hp0 := h p0
    have hhigh := h high
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp0 hhigh ⊢
    linarith only [hp0,hhigh]
  case p6 =>
    have hp5 := h p5
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp5 ⊢
    linarith only [hp5]
  case p7 =>
    have hp0 := h p0
    have hhigh := h high
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp0 hhigh ⊢
    linarith only [hp0,hhigh]
  case p8 =>
    have hp7 := h p7
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp7 ⊢
    linarith only [hp7]
  case low =>
    have hp4 := h p4
    have hp6 := h p6
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp4 hp6 ⊢
    linarith only [hp4,hp6]
  case high =>
    have hhigh := h high
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hhigh ⊢
    linarith only [hhigh,hu]

set_option maxHeartbeats 1600000 in
theorem Safe.repair {x y : ℝ} (h : Safe x y) (hx : 0 ≤ x) :
    Safe (step Rule.repair x) (y + scale * reward Rule.repair x - charge) := by
  intro j
  cases j
  case p0 =>
    have hp8 := h p8
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp8 ⊢
    linarith only [hp8]
  case p1 =>
    have hlow := h low
    have hp2 := h p2
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hlow hp2 ⊢
    linarith only [hlow,hp2]
  case p2 =>
    have hlow := h low
    have hp2 := h p2
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hlow hp2 ⊢
    linarith only [hlow,hp2]
  case p3 =>
    have hp2 := h p2
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp2 ⊢
    linarith only [hp2]
  case p4 =>
    have hlow := h low
    have hp2 := h p2
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hlow hp2 ⊢
    linarith only [hlow,hp2]
  case p5 =>
    have hp4 := h p4
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp4 ⊢
    linarith only [hp4]
  case p6 =>
    have hlow := h low
    have hp2 := h p2
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hlow hp2 ⊢
    linarith only [hlow,hp2]
  case p7 =>
    have hp6 := h p6
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp6 ⊢
    linarith only [hp6]
  case p8 =>
    have hlow := h low
    have hp2 := h p2
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hlow hp2 ⊢
    linarith only [hlow,hp2]
  case low =>
    have hlow := h low
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hlow ⊢
    linarith only [hlow,hx]
  case high =>
    have hp3 := h p3
    have hp5 := h p5
    simp only [line,scale,charge,step,fromBad,fromGood,reward] at hp3 hp5 ⊢
    linarith only [hp3,hp5]

def excess (p : Policy) (x : ℝ) (n : ℕ) :=
  scale * total p x n - (n : ℝ) * charge

theorem add_step (p : Policy) (x : ℝ) (n : ℕ) :
    excess p x (n+1) =
      excess p x n + scale * reward (p n) (good p x n) - charge := by
  simp only [excess,total,sum_range_succ,Nat.cast_succ]
  ring

theorem all_steps (p : Policy) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    Safe (good p x n) (excess p x n) := by
  induction n with
  | zero =>
    intro j
    simpa [excess,total,good] using (bounded j hx hu).2
  | succ n ih =>
    obtain ⟨h,u⟩ := valid p hx hu n
    rw [add_step,good]
    cases p n
    · exact ih.work u
    · exact ih.repair h

theorem upper (p : Policy) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    total p x n ≤ (n : ℝ) * gain + 5 := by
  have h := all_steps p hx hu n p0
  obtain ⟨a,b⟩ := valid p hx hu n
  have z := (bounded p0 a b).1
  rw [excess,ratio] at h
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [h,z]

end Machine
end

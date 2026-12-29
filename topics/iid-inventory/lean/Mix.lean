import Grid

namespace Inventory
noncomputable section

def mix (u a b : ℝ) := (1-u)*a+u*b
def line (f : ℤ → ℝ) (i : ℤ) (u : ℝ) := mix u (f i) (f (i+1))

/-- Three pairs of endpoints realize the two marginals when the
post-order fractional part is the larger of the two. -/
theorem up {a b c d t u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) (hb : u+z ≤ 1)
    (ac : a ≤ t+c) (ad : a ≤ t+d) (bd : b ≤ t+d) :
    mix u a b ≤ t + mix (u+z) c d := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left ad hz, mul_le_mul_of_nonneg_left bd hu]

/-- If the sum crosses an integer the relevant post-order endpoints
are shifted up one unit. -/
theorem down {a b c d t u z : ℝ} (hu : u ≤ 1) (hz : z ≤ 1) (hb : 1 ≤ u+z)
    (ac : a ≤ t+c) (bc : b ≤ t+c) (bd : b ≤ t+d) :
    mix u a b ≤ t + mix (u+z-1) c d := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left bc (sub_nonneg.mpr hz),
    mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr hb)]

theorem segment {q : ℝ} (low : 0 ≤ q) (high : q ≤ 3) :
    ∃ (k : ℤ) (z : ℝ), 0 ≤ k ∧ k ≤ 2 ∧ 0 ≤ z ∧ z ≤ 1 ∧ q = k+z := by
  by_cases e : q ≤ 1
  · exact ⟨0,q,le_rfl,by decide,low,e,by simp⟩
  by_cases g : q ≤ 2
  · exact ⟨1,q-1,by decide,by decide,by linarith,by linarith,by push_cast; ring⟩
  exact ⟨2,q-2,by decide,by decide,by linarith,by linarith,by push_cast; ring⟩

/-- Round the initial and post-order quantities together so that the
integer order never exceeds capacity. At positive real orders a full
setup charge is available even if a rounded order would be zero. -/
theorem pair (n : ℕ) (i : ℤ) {u q : ℝ} (u₀ : 0 ≤ u) (u₁ : u ≤ 1)
    (q₀ : 0 ≤ q) (q₁ : q ≤ 3) :
    ∃ (j : ℤ) (v : ℝ), 0 ≤ v ∧ v ≤ 1 ∧ (i:ℝ) + u + q = j + v ∧
      line (F n) i u ≤ W (n+1) * (purchase q - q) + line (G n) j v := by
  by_cases h : q = 0
  · subst q
    refine ⟨i,u,u₀,u₁,by ring,?_⟩
    simp only [purchase,↓reduceIte,add_zero,sub_self,mul_zero,zero_add,line,mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (stay n i) (sub_nonneg.mpr u₁))
      (mul_le_mul_of_nonneg_left (stay n _) u₀)
  have e : W (n+1)*(purchase q - q) = 5*W (n+1) := by
    rw [purchase,ite_eq_right_iff.mpr (fun g => (h g).elim)]
    ring
  obtain ⟨k,z,k₀,k₁,z₀,z₁,hq⟩ := segment q₀ q₁
  rw [e]
  have a := enter n i k k₀ (by omega)
  have b := enter n i (k+1) (by omega) (by omega)
  have c := enter n (i+1) k k₀ (by omega)
  have d := enter n (i+1) (k+1) (by omega) (by omega)
  rw [← add_assoc] at b
  rw [show i+1+k = i+k+1 by omega] at c
  rw [show i+1+(k+1) = i+k+1+1 by omega] at d
  rcases le_total (u+z) 1 with h₁ | h₂
  · exact ⟨i+k,u+z,add_nonneg u₀ z₀,h₁,by rw [hq]; push_cast; ring,up u₀ z₀ h₁ a b c⟩
  · exact ⟨i+k+1,u+z-1,by linarith,by linarith,by rw [hq]; push_cast; ring,down u₁ z₁ h₂ b c d⟩

end
end Inventory

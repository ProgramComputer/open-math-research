import Box

noncomputable section
namespace Routing.System
variable {M : System} {v w : Table} {D g : ℝ}

theorem arrive_le {i j : ℕ} {d : ℝ}
    (now : v i j ≤ w i j + d)
    (one : i < M.a → v (i+1) j ≤ w (i+1) j + d)
    (two : j < M.b → v i (j+1) ≤ w i (j+1) + d) :
    M.high v i j ≤ M.high w i j + d ∧ M.forced v i j ≤ M.forced w i j + d := by
  have ha (h : i < M.a) (c : ℝ) :
      c + v (i+1) j ≤ c + w (i+1) j + d := by linarith only [one h]
  have hb (h : j < M.b) (c : ℝ) :
      c + v i (j+1) ≤ c + w i (j+1) + d := by linarith only [two h]
  unfold high forced
  constructor
  · split
    next h => exact ha h _
    split
    next h => exact hb h _
    exact now
  split
  next h => exact hb h _
  split
  next h =>
    apply max_le
    · exact now.trans (add_le_add_left (le_max_left _ _) d)
    · exact (ha h _).trans (add_le_add_left (le_max_right _ _) d)
  exact now

theorem rhs_le {i j : ℕ} {d e : ℝ}
    (now : v i j ≤ w i j + d)
    (one : i < M.a → v (i+1) j ≤ w (i+1) j + d)
    (two : j < M.b → v i (j+1) ≤ w i (j+1) + d)
    (da : v (i-1) j ≤ w (i-1) j + e)
    (db : v i (j-1) ≤ w i (j-1) + e) :
    M.rhs v i j ≤ M.rhs w i j + (M.h + M.l)*d + ((i:ℝ)+j)*e := by
  obtain ⟨ha,hb⟩ := arrive_le now one two
  unfold rhs
  linarith only [mul_le_mul_of_nonneg_left ha M.h0, mul_le_mul_of_nonneg_left hb M.l0,
    mul_le_mul_of_nonneg_left da (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_left db (Nat.cast_nonneg (α := ℝ) j)]

theorem rhs_shift {i j : ℕ} {d : ℝ} (h : M.valid i j)
    (diff : ∀ x y, M.valid x y → v x y ≤ w x y + d) :
    M.rhs v i j ≤ M.rhs w i j + (M.h + M.l)*d + ((i:ℝ)+j)*d :=
  rhs_le (diff i j h) (fun ha => diff _ _ ⟨ha,h.2⟩) (fun hb => diff _ _ ⟨h.1,hb⟩)
    (diff _ _ h.decrA) (diff _ _ h.decrB)

theorem rhs_mono {i j} (h : M.valid i j)
    (diff : ∀ x y, M.valid x y → v x y ≤ w x y) :
    M.rhs v i j ≤ M.rhs w i j := by
  simpa using rhs_shift (v := v) (w := w) (d := 0) h (by simpa using diff)

/-- At a nonnegative maximum difference the drift cannot grow. -/
theorem compare_at (hD : 0 ≤ D) {i j} (h : M.valid i j)
    (nn : 0 ≤ v i j - w i j)
    (mx : ∀ x y, M.valid x y → v x y - w x y ≤ v i j - w i j) :
    M.drift D v i j ≤ M.drift D w i j := by
  have m := rhs_shift (d := v i j - w i j) (v := v) (w := w) h
    (fun x y hxy => by linarith only [mx x y hxy])
  unfold drift coeff
  linarith only [m, mul_nonneg hD nn]

end Routing.System
end

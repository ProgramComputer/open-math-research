import KtPotential

namespace Split

/-- For a convex function, spreading a pair at fixed sum increases its sum of values. -/
private theorem convex_pair {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {x y u v : ℝ} (hu : 0 < u) (hux : u ≤ x) (hxy : x ≤ y) (hs : x + y = u + v) :
    f x + f y ≤ f u + f v := by
  rcases hux.eq_or_lt with h | h
  · rw [h, show v = y by linarith]
  have huv : 0 < v - u := by linarith
  let a := (x - u) / (v - u)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hux) huv.le
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one huv).mpr (by linarith))
  have h₁ := hf.2 hu (by linarith : 0 < v) hb ha (by ring)
  have h₂ := hf.2 hu (by linarith : 0 < v) ha hb (by ring)
  simp only [smul_eq_mul] at h₁ h₂
  have he : a * (v - u) = x - u := div_mul_cancel₀ _ huv.ne'
  rw [show (1 - a) * u + a * v = x by linarith] at h₁
  rw [show a * u + (1 - a) * v = y by linarith] at h₂
  linarith only [h₁, h₂]

private theorem gamma_pair {x y u v : ℝ}
    (hu : 0 < u) (hux : u ≤ x) (hxy : x ≤ y) (hs : x + y = u + v) :
    Real.Gamma x * Real.Gamma y ≤ Real.Gamma u * Real.Gamma v := by
  have gx := Real.Gamma_pos_of_pos (hu.trans_le hux)
  have gy := Real.Gamma_pos_of_pos ((hu.trans_le hux).trans_le hxy)
  have gu := Real.Gamma_pos_of_pos hu
  have gv := Real.Gamma_pos_of_pos (by linarith : 0 < v)
  rw [← Real.log_le_log_iff (mul_pos gx gy) (mul_pos gu gv),
      Real.log_mul gx.ne' gy.ne', Real.log_mul gu.ne' gv.ne']
  exact convex_pair Real.convexOn_log_Gamma hu hux hxy hs

/-- The potential is nondecreasing on the nonnegative half of its betting domain. -/
theorem pot_mono (t : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ t) :
    pot t x ≤ pot t y := by
  unfold pot
  rw [mul_assoc, mul_assoc (2 ^ t : ℝ) (Real.Gamma (((t : ℝ) + 1 + y) / 2))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm, mul_comm (Real.Gamma (((t : ℝ) + 1 + y) / 2))]
  apply gamma_pair <;> linarith

/-- The shift decreases the first Gamma argument by half the shift and increases
the second by the same amount. The base case follows by spreading the pair.
Each further step in the first argument uses the Gamma recurrence. -/
private theorem gamma_shift (n k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) :
    (1 - n * d) * (Real.Gamma (n + 1 / 2 : ℝ) * Real.Gamma (k + 1 / 2 : ℝ)) ≤
    Real.Gamma (n + 1 / 2 - d / 2 : ℝ) * Real.Gamma (k + 1 / 2 + d / 2 : ℝ) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, one_mul, zero_add]
    apply gamma_pair <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  | succ n ih =>
    have hn : 0 < (n : ℝ) + 1 / 2 := by positivity
    have hp : 0 < (n : ℝ) + 1 / 2 - d / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    -- The difference is n * d * (1 + d / 2), so the argument also
    -- applies when the proposed lower bound is negative.
    have hstep : (1 - ((n : ℝ) + 1) * d) * (n + 1 / 2) ≤
        (n + 1 / 2 - d / 2) * (1 - n * d) := by
      linarith only [show 0 ≤ (n : ℝ) * d * (1 + d / 2) by positivity]
    rw [Nat.cast_succ, show (n : ℝ) + 1 + 1 / 2 = n + 1 / 2 + 1 by ring,
        show (n : ℝ) + 1 / 2 + 1 - d / 2 = n + 1 / 2 - d / 2 + 1 by ring,
        Real.Gamma_add_one hn.ne', Real.Gamma_add_one hp.ne',
        mul_assoc (n + 1 / 2 : ℝ), ← mul_assoc, mul_assoc (n + 1 / 2 - d / 2 : ℝ)]
    refine (mul_le_mul_of_nonneg_right hstep ?_).trans ?_
    · exact (mul_pos (Real.Gamma_pos_of_pos hn) (Real.Gamma_pos_of_pos (by positivity))).le
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hp.le

/-- A deterministic lower bound for a small leftward shift from an integer position. -/
theorem pot_shift (n k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) :
    (1 - n * d) * pot (n + k) ((n : ℝ) - k) ≤ pot (n + k) ((n : ℝ) - k - d) := by
  unfold pot
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc (2 ^ (n + k) : ℝ), mul_assoc (2 ^ (n + k) : ℝ), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Nat.cast_add,
      show ((n : ℝ) + k + 1 + (n - k)) / 2 = n + 1 / 2 by ring,
      show ((n : ℝ) + k + 1 - (n - k)) / 2 = k + 1 / 2 by ring,
      show ((n : ℝ) + k + 1 + (n - k - d)) / 2 = n + 1 / 2 - d / 2 by ring,
      show ((n : ℝ) + k + 1 - (n - k - d)) / 2 = k + 1 / 2 + d / 2 by ring]
  exact gamma_shift n k hd hd'

end Split

import LegMoments

noncomputable section
namespace CellAverage

/-- The derivative reproduces the endpoint moment of its parity
through all exponents required for the square trace bound. -/
theorem derivative_rep (n i : ℕ) (hi : i ≤ n+1) :
    legD n (fun j => moment (j+i)) = endPt (n+i) := by
  change legendre (n+1) (fun j => (j:ℝ)*moment (j-1+i)) = _
  have e (j : ℕ) : (j:ℝ) * moment (j-1+i) =
      endPt (j+(i+1))- (i:ℝ) * moment (j+(i-1)) := by
    rw [eq_sub_iff_add_eq]
    exact shift_integrate i j
  simp_rw [e]
  rw [(leg_degree _).row.sub,(leg_degree _).row.scale,leg_endpoint,leg_orth _ _ (by omega),
    mul_zero,sub_zero]
  unfold endPt
  split_ifs <;> first | rfl | omega

theorem legendre_tilted : LegendreTest := by
  intro n h
  refine ⟨tilted_degree n h,fun i => tilted_endpoint _ _ _,?_⟩
  intro i hi
  have e := (tilted_degree n h).row
  unfold scaledMoment
  rw [e.sub,e.scale,tilted_endpoint]
  change (1-h*capacity n)*legendre n (fun j => moment (j+i)) +
    h*legD n (fun j => moment (j+i)) - h*endPt (n+i) = 0
  rw [derivative_rep _ _ (by omega),leg_orth _ _ hi]
  ring

theorem tilted_zero (n : ℕ) : tilted n 0 = legendre n := by
  funext w
  simp [tilted]

theorem legendre_one (n : ℕ) : rowVal (legendre n) 1 = 1 := by
  unfold rowVal
  simp only [one_pow,leg_normalized]

theorem legendre_ne (n : ℕ) : legendre n ≠ 0 := by
  intro h
  have e := legendre_one n
  rw [h] at e
  exact zero_ne_one e

#print axioms legendre_tilted

end CellAverage

import LegUpper

noncomputable section
namespace CellAverage

theorem leg_raise (n : ℕ) (x : ℝ) :
    rowVal (legendre (n+1)) x = x*rowVal (legendre n) x -
      (1-x^2)/((n:ℝ)+1)*rowVal (diffRow (legendre n)) x := by
  have d := (leg_degree n).row
  unfold rowVal diffRow
  rw [← d.scale,← d.scale,← d.sub]
  change legendre n (raiseTerm n (fun i => x^i)) = _
  apply congrArg (legendre n)
  funext j
  cases j <;> simp [raiseTerm,pow_succ]
  ring

theorem strict_energy {m f g x : ℝ} (pos : 0 < m) (lo : 0 ≤ x) (hi : x < 1)
    (e : m*(m+1)*f^2+(1-x^2)*g^2 ≤ m*(m+1)) :
    x*f-(1-x^2)/(m+1)*g < 1 := by
  have sq : 0 < 1-x^2 := by nlinarith
  have u : m*((m+1)*x*f-(1-x^2)*g)^2 < m*(m+1)^2 := by
    have t := mul_le_mul_of_nonneg_left e (show 0 ≤ m+x^2 by positivity)
    have s := mul_nonneg (mul_nonneg sq.le (by positivity : 0 ≤ m+1))
      (sq_nonneg (m*f+x*g))
    linarith only [s,t,mul_pos sq (show 0 < m*(m+1) by positivity)]
  have r := lt_of_mul_lt_mul_left u pos.le
  have w : (m+1)*x*f-(1-x^2)*g < m+1 := by
    nlinarith only [r,pos,sq_nonneg ((m+1)*x*f-(1-x^2)*g-(m+1))]
  field_simp
  linarith only [w]

theorem leg_strict {n : ℕ} (hn : 0 < n) {x : ℝ} (lo : 0 ≤ x) (hi : x < 1) :
    rowVal (legendre n) x < 1 := by
  obtain _|n := n
  · omega
  rw [leg_raise]
  by_cases u : n=0
  · subst n
    simpa [rowVal,legendre,diffRow] using hi
  exact strict_energy (Nat.cast_pos.mpr (Nat.pos_of_ne_zero u)) lo hi
    (trace_energy n lo hi.le)

end CellAverage

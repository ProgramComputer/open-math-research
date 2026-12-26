import MaxContinuity

/-!
When corner evaluation is nonzero on every nonzero optimizing
polynomial, the maximizing space is a line. Subtracting a suitable
multiple of a normalized optimizer leaves a zero at the corner.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {u : ℝ} {q p : Poly}

theorem CornerCondition.attain (c : CornerCondition n) (lo : 0 < u) (hi : u ≤ 1) :
    ∃ q, BestRoot n u q ∧ val q 1 1 = 1 := by
  obtain ⟨p,h⟩ := best_exists n lo hi
  have cp := c u lo hi p h.degree h.nonzero h.zero
  let q := rescale p (val p 1 1)⁻¹
  have eq : val q 1 1 = 1 := inv_mul_cancel₀ cp
  have ne : q ≠ 0 := by
    intro e
    rw [e] at eq
    exact zero_ne_one eq
  exact ⟨q,best_of_zero lo hi (h.degree.constMul _) ne (rescale_zero h.degree h.zero _),eq⟩

theorem CornerCondition.proportional (c : CornerCondition n) (lo : 0 < u) (hi : u ≤ 1)
    (b : BestRoot n u q) (corner : val q 1 1 = 1) (dp : Degree n p)
    (z : residual u (squareRate n u) (square p) = 0) (w : Table) :
    p w = val p 1 1 * q w := by
  let t := -val p 1 1
  let r : Poly := fun v => p v + t*q v
  have d : Degree n r := dp.plus (b.degree.constMul t)
  have vanish : residual u (squareRate n u) (square r) = 0 := by
    unfold r
    rw [dp.residual_variation b.degree,z,b.annQ p dp,b.zero]
    ring
  have h : r = 0 := by
    by_contra ne
    apply c u lo hi r d ne vanish
    change val p 1 1 + t*val q 1 1 = 0
    rw [corner]
    unfold t
    ring
  have g : p w + (-val p 1 1)*q w = 0 := congrFun h w
  linarith only [g]

theorem CornerCondition.select (c : CornerCondition n) :
    ∃ Q : ℝ → Poly, ∀ u, 0 < u → u ≤ 1 → BestRoot n u (Q u) ∧ val (Q u) 1 1 = 1 := by
  have pick (u : ℝ) : ∃ q, 0 < u → u ≤ 1 → BestRoot n u q ∧ val q 1 1 = 1 := by
    by_cases h : 0 < u ∧ u ≤ 1
    · obtain ⟨q,hq⟩ := c.attain h.1 h.2
      exact ⟨q,fun _ _ => hq⟩
    exact ⟨0,fun hu hl => (h ⟨hu,hl⟩).elim⟩
  choose Q hQ using pick
  exact ⟨Q,hQ⟩

end CellAverage

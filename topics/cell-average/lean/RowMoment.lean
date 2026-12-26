import RowRoots

/-! Positivity for the two moment sequences needed to start the rule. -/
noncomputable section
namespace CellAverage

def lobattoMoment (i : ℕ) := moment i - moment (i+2)

theorem rowX_area (f : RowFn) : area (rowXPoly f) = f moment := by
  have z : moment 0 = 1 := by norm_num [moment,endPt]
  simp only [area,rowXPoly,z,mul_one]

/-- If a nonnegative row has zero average, bound its square by a
constant times the row. The resulting zero mean square forces every
coefficient to vanish by the two-dimensional definiteness lemma. -/
theorem moment_positive (n : ℕ) : RowPositive n moment := by
  intro f hf hne h
  have hf' : Degree ((2*n)/2) (rowXPoly f) := hf.rowX.mono (by omega)
  have a : positive n (rowXPoly f) := by
    refine ⟨hf.rowX,fun x y a b _ _ => ?_⟩
    rw [rowX_val]
    exact h x (abs_le.mpr ⟨a,b⟩)
  rw [← rowX_area f]
  apply (area_nonneg a).lt_of_ne
  intro z
  obtain ⟨K,_,hk⟩ := hf.row.bound
  have q : positive (2*n) (fun w => K*rowXPoly f w + (-1)*square (rowXPoly f) w) := by
    refine ⟨((hf.rowX.mono (by omega)).constMul K).plus (hf'.sq.constMul (-1)),?_⟩
    intro x y c d _ _
    change 0 ≤ K*val (rowXPoly f) x y + (-1)*val (square (rowXPoly f)) x y
    rw [hf.rowX.evalSquare,rowX_val]
    have b := abs_le.mpr ⟨c,d⟩
    linarith only [mul_le_mul_of_nonneg_right (le_of_abs_le (hk x b)) (h x b)]
  have e := area_nonneg q
  change 0 ≤ K*area (rowXPoly f) + (-1)*area (square (rowXPoly f)) at e
  rw [← z] at e
  have sq : area (square (rowXPoly f)) = 0 :=
    le_antisymm (by linarith only [e]) (area_nonneg hf'.positiveSquare)
  apply hne
  funext v
  change f v = 0
  simpa only [rowXPoly,mul_one] using hf.rowX.of_area_zero sq v (fun _ => 1)

def rowDensity : RowFn := fun w => w 0 - w 2

theorem rowDensity_degree : RowDegree 2 rowDensity := by
  change Degree 2 (fun w => w 0 0 - w 2 0)
  simpa only [one_mul,neg_one_mul,add_zero,sub_eq_add_neg] using
    Degree.step 0 0 1 (by decide : 0+0 ≤ 2)
      (Degree.step 2 0 (-1) (by decide : 2+0 ≤ 2) Degree.zero)

theorem rowDensity_val (x : ℝ) : rowVal rowDensity x = 1 - x^2 := by
  simp [rowVal,rowDensity]

/-- The density 1-x² preserves nonnegativity. Multiplying a nonzero
polynomial by this density also preserves nonvanishing. -/
theorem lobatto_positive (n : ℕ) : RowPositive n lobattoMoment := by
  intro f hf nf h
  let g := rowDensity
  have hg := rowDensity_degree
  have ng : g ≠ 0 := by
    intro e
    have z : rowVal g 0 = 1 - (0:ℝ)^2 := rowDensity_val 0
    rw [e] at z
    norm_num [rowVal] at z
  change 0 < rowMul f g moment
  apply moment_positive (n+2) _ (hf.mul hg) (hf.mul_ne_zero hg nf ng)
  intro x hx
  rw [hf.evalMul hg,rowDensity_val]
  apply mul_nonneg (h x hx)
  rw [← sq_abs]
  exact sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) hx)

variable {n : ℕ} {f : RowFn}

theorem RowDegree.gauss_roots (hf : RowDegree n f) (hne : f ≠ 0)
    (horth : ∀ i < n, f (fun j => moment (j+i)) = 0) :
    ∃ x : ℕ → ℝ, RowRoots n f x :=
  hf.orthogonal_roots hne (moment_positive _) horth

theorem RowDegree.lobatto_roots (hf : RowDegree n f) (hne : f ≠ 0)
    (horth : ∀ i < n, f (fun j => lobattoMoment (j+i)) = 0) :
    ∃ x : ℕ → ℝ, RowRoots n f x :=
  hf.orthogonal_roots hne (lobatto_positive _) horth

end CellAverage

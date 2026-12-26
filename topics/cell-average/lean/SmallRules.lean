import Reduction

noncomputable section
namespace CellAverage

private theorem single_term (i : ℕ) : Degree i (fun w => w i 0) := by
  simpa only [one_mul, add_zero] using
    (Degree.step (k:=i) i 0 1 (by omega) (Degree.zero (k:=i)))

/-- For affine data the two edge averages together give twice the area average. -/
theorem rule_zero (u : ℝ) : HasRule 0 u := by
  let r : Cubature 0 u (1/2) :=
    { count := 0, x := fun _ => 0, y := fun _ => 0, w := fun _ => 0
      xCell := by simp
      yCell := by simp
      pos := by simp
      evenMoments := by
        intro i j hij
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst i j
        norm_num [mono,moment,endPt] }
  refine ⟨1/2,⟨r⟩,_,single_term 0,by simp [val],?_⟩
  norm_num [residual,area,boundary,edgeX,edgeY,square,moment,endPt]

/-- When the square root is linear, use the origin and the reflected
pair (0, ±1). The x² moment vanishes at the critical rate. -/
theorem rule_one (u : ℝ) (lo : 0 < u) : HasRule 1 u := by
  let a := 1/(4+2*u)
  have pa : 0 < a := by unfold a; positivity
  have eq : (4+2*u)*a = 1 := mul_one_div_cancel (by positivity)
  let r : Cubature 1 u a :=
    { count := 2, x := fun _ => 0, y := fun l => if l = 0 then 0 else 1
      w := fun l => if l = 0 then (2+2*u/3)*a else 4*u*a/3
      xCell := by simp
      yCell := by intro l _; split <;> norm_num
      pos := by intro l _; split <;> positivity
      evenMoments := by
        intro i j hij
        have h : i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 := by omega
        rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
          norm_num [mono,moment,endPt,Finset.sum_range_succ] <;> linarith only [eq] }
  refine ⟨a,⟨r⟩,_,single_term 1,by simp [val],?_⟩
  norm_num [residual,area,boundary,edgeX,edgeY,square,moment,endPt]
  linarith only [eq]

end CellAverage

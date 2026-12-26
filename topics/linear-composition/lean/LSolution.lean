import LScaling
import LWitness

namespace Composition

/-- With u = 1 - μ t the root polynomial factors into a linear term
and a quadratic that stays strictly negative on the whole interval. -/
private theorem unique_root (t : ℝ) (ht : Root (11/27) t) : t = 27/44 := by
  obtain ⟨hl,hu,he⟩ := ht
  let u := 1 - 11/27*t
  have hu0 : 0 ≤ u := by unfold u; linarith
  have hu1 : u ≤ 1 := by unfold u; linarith
  have hn : 4*u^2+3*u-18 < 0 := by
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]
  have eq : (4*u-3)*(4*u^2+3*u-18) = 0 := by unfold u; linarith only [he]
  have f := (mul_eq_zero.mp eq).resolve_right hn.ne
  unfold u at f
  linarith

/-- One shared instance disproves both the scaling reduction and the proposed
worst-case value, including the unrestricted and symmetric operator classes. -/
theorem separation : Counterexample := by
  obtain ⟨M,A,g,G,x,z,hc,hs,H,hz,hx,hgap⟩ := witness
  refine ⟨11/27,0,25/18,27/44,243/3200,by norm_num,by norm_num,le_rfl,by norm_num,
    rfl,by norm_num,by norm_num,by norm_num [Root],unique_root,
    by norm_num [scaleSq, max_def, min_def],by norm_num [scaleSq, max_def, min_def],
    scalar,2,M,A,g,G,x,z,hc,hs,H,remainder H (by norm_num),hz,hx,hgap,?_⟩
  have value : Formula (11/27) 0 (25/18) (27/44) = 243/3200 := by
    norm_num [Formula, scaleSq, max_def, min_def]
  rw [value]
  exact hgap

#print axioms separation
end Composition

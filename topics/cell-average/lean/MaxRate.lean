import MaxTest
import Normalized

/-! Elementary bounds on the rate, using the constant witness and
positivity of the traces. The denominator may vanish on some squares. -/
noncomputable section
namespace CellAverage
open Finset

variable {n : ℕ} {u : ℝ} {p : Poly}

theorem Degree.half_twice (d : Degree n p) : Degree (2*n/2) p :=
  d.mono (by omega)

theorem Degree.coeff_zero (d : Degree n p)
    (h : ∀ i j, i+j ≤ n → coeff p i j = 0) : p = 0 := by
  funext w
  change p w = 0
  rw [← d.expand]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j hj
  have := mem_range.mp hj
  rw [h i j (by omega),zero_mul]

theorem Degree.area_strict (d : Degree n p) (ne : p ≠ 0) :
    0 < area (square p) := by
  apply (area_nonneg d.half_twice.positiveSquare).lt_of_ne
  intro e
  exact ne (d.coeff_zero (fun i j _ => d.of_area_zero e.symm (entry i) (entry j)))

theorem Degree.trace_lower (d : Degree n p) (lo : 0 < u) (hi : u ≤ 1) :
    0 ≤ boundary u (square p) :=
  boundary_nonneg d.half_twice.positiveSquare (by linarith) hi

theorem rate_trial (n : ℕ) (u : ℝ) : 1/2 ∈ ratios u (squares (2*n)) := by
  let p : Poly := fun w => w 0 0
  have d : Degree n p := by
    simpa only [one_mul,add_zero,p] using Degree.step 0 0 1 (by omega : 0+0 ≤ n) Degree.zero
  have a : area (square p) = 1 := by norm_num [area,square,p,moment,endPt]
  have b : boundary u (square p) = 2 := by
    norm_num [boundary,edgeX,edgeY,square,p,moment,endPt]
  exact ⟨_,⟨p,d.half_twice,rfl⟩,by rw [b]; norm_num,by rw [a,b]⟩

theorem rate_set_lower (lo : 0 < u) (hi : u ≤ 1) (c : ℝ)
    (hc : c ∈ ratios u (squares (2*n))) : 0 ≤ c := by
  rcases hc with ⟨_,⟨p,d,rfl⟩,_,rfl⟩
  exact div_nonneg (area_nonneg d.positiveSquare)
    (boundary_nonneg d.positiveSquare (by linarith) hi)

theorem rate_bdd (n : ℕ) (lo : 0 < u) (hi : u ≤ 1) : BddBelow (ratios u (squares (2*n))) :=
  ⟨0,fun _ e => rate_set_lower lo hi _ e⟩

theorem squareRate_lower (n : ℕ) (lo : 0 < u) (hi : u ≤ 1) : 0 ≤ squareRate n u :=
  le_csInf ⟨_,rate_trial n u⟩ (rate_set_lower lo hi)

theorem squareRate_upper (n : ℕ) (lo : 0 < u) (hi : u ≤ 1) : squareRate n u ≤ 1/2 :=
  csInf_le (rate_bdd n lo hi) (rate_trial n u)

theorem squareRate_psd (lo : 0 < u) (hi : u ≤ 1) (p : Poly) (d : Degree n p) :
    0 ≤ residual u (squareRate n u) (square p) := by
  unfold residual
  rcases (d.trace_lower lo hi).eq_or_lt with e|b
  · rw [← e,mul_zero,sub_zero]
    exact area_nonneg d.half_twice.positiveSquare
  apply sub_nonneg.mpr
  apply (le_div_iff₀ b).mp
  exact csInf_le (rate_bdd n lo hi) ⟨_,⟨p,d.half_twice,rfl⟩,b.ne',rfl⟩

end CellAverage

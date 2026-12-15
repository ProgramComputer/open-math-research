import GainBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Gain
variable {P W U Y : Type} [MetricSpace P] [MetricSpace W] [MetricSpace U] [MetricSpace Y]

theorem sq_tri (x y z : P) :
    dist x z ^ 2 ≤ 2 * dist x y ^ 2 + 2 * dist y z ^ 2 := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2
  linarith only [h, sq_nonneg (dist x y - dist y z)]

theorem gap_symm (x y : P × W) : sqGap x y = sqGap y x := by
  unfold sqGap
  rw [dist_comm x.1, dist_comm x.2]

theorem gap_tri (x y z : P × W) : sqGap x z ≤ 2*sqGap x y + 2*sqGap y z := by
  unfold sqGap
  linarith only [sq_tri x.1 y.1 z.1, sq_tri x.2 y.2 z.2]

theorem gap_nonneg (x y : P × W) : 0 ≤ sqGap x y := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem sq_perturb (x y z : P) (b : ℝ) (hb : 0 < b) :
    dist x z ^ 2 ≤ (1+b) * dist y z ^ 2 + ((1+b)/b) * dist x y ^ 2 := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2
  have mul := congrArg (fun k : ℝ => k * dist x y ^ 2) (div_mul_cancel₀ (1+b) hb.ne')
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul, mul_le_mul_of_nonneg_left h hb.le, sq_nonneg (b * dist y z - dist x y)]

namespace Plant
variable (A : Plant P W U Y)

theorem step_cont : Continuous (Function.uncurry A.step) :=
  A.cfp.prodMk (A.cs.comp (continuous_snd.comp continuous_fst))

theorem loss_cont : Continuous (Function.uncurry A.loss) :=
  ((A.ch.dist continuous_const).pow 2).add
    ((continuous_snd.dist (A.cpu.comp (continuous_snd.comp continuous_fst))).pow 2)

theorem loss_nonneg (x : P × W) (u : U) : 0 ≤ A.loss x u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem growth (x y : P × W) (u : U) :
    sqGap (A.step x u) (A.step y u) ≤
      (2 * (A.hi / A.lo) + 3 * A.L) * sqGap x y := by
  have g : dist (A.fp x.1 u x.2) (A.fp y.1 u x.2) ^ 2 ≤
      (A.hi/A.lo) * dist x.1 y.1 ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ A.hlo]
    have vp : 0 ≤ A.Vs x.1 y.1 x.2 :=
      (mul_nonneg A.hlo.le (sq_nonneg _)).trans (A.sl _ _ _)
    linarith only [A.sl (A.fp x.1 u x.2) (A.fp y.1 u x.2) (A.s x.2),
      A.inc x.1 y.1 u x.2, A.su x.1 y.1 x.2, mul_le_of_le_one_left vp A.hr1.le]
  simp only [sqGap, step]
  linarith only [g, sq_tri (A.fp x.1 u x.2) (A.fp y.1 u x.2) (A.fp y.1 u y.2),
    A.plantLip y.1 u x.2 y.2, A.exoLip x.2 y.2,
    mul_nonneg A.hL.le (sq_nonneg (dist x.1 y.1)),
    mul_nonneg (div_pos A.hhi A.hlo).le (sq_nonneg (dist x.2 y.2))]

theorem compare_residual (x y : P × W) :
    A.residual x ≤ 2 * A.residual y + (4+4*A.L) * sqGap x y := by
  unfold residual sqGap
  have h := A.targetLip x.2 y.2
  rw [dist_comm (A.px x.2)] at h
  have ht : dist x.1 (A.px x.2) ≤
      dist y.1 (A.px y.2) + (dist x.1 y.1 + dist (A.px y.2) (A.px x.2)) := by
    linarith only [dist_triangle x.1 y.1 (A.px x.2), dist_triangle y.1 (A.px y.2) (A.px x.2)]
  linarith only [pow_le_pow_left₀ dist_nonneg ht 2,
    sq_nonneg (dist y.1 (A.px y.2) - (dist x.1 y.1 + dist (A.px y.2) (A.px x.2))),
    sq_nonneg (dist x.1 y.1 - dist (A.px y.2) (A.px x.2)),
    h, sq_nonneg (dist x.2 y.2), mul_nonneg A.hL.le (sq_nonneg (dist x.1 y.1)),
    sq_nonneg (dist x.1 y.1)]

theorem perturb (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y u, A.loss x u ≤ (1+b)*A.loss y u + C*sqGap x y := by
  have hc : 0 < (1+b)/b := by positivity
  refine ⟨(1+b)/b * (2*A.L), mul_pos hc (mul_pos (by norm_num) A.hL), ?_⟩
  intro x y u
  have hv := sq_perturb (A.pu x.2) (A.pu y.2) u b hb
  rw [dist_comm (A.pu x.2) u, dist_comm (A.pu y.2) u] at hv
  have h := A.outLip x.1 y.1 u x.2 y.2
  simp only [sqGap] at h
  unfold loss sqGap
  linarith only [hv, sq_perturb (A.h x.1 u x.2) (A.h y.1 u y.2) A.zero b hb,
    mul_le_mul_of_nonneg_left h hc.le,
    mul_le_mul_of_nonneg_left (A.inputLip x.2 y.2) hc.le,
    mul_nonneg (mul_pos hc A.hL).le (sq_nonneg (dist x.1 y.1))]

end Plant
end Gain

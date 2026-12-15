import GainPlant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Translate (12) from the comparison distances to the two weighted
distances in (4). Obtain the signal step inequality from (35a,b). -/
namespace Gain.Plant
noncomputable section
variable {P W U Y : Type} [MetricSpace P] [MetricSpace W] [MetricSpace U] [MetricSpace Y]
    (A : Plant P W U Y)

def cu := A.c₁ * A.R.inverse
def cy := A.c₂ * A.Q.inverse
theorem hcu : 0 < A.cu := mul_pos A.hc₁ A.R.hinv
theorem hcy : 0 < A.cy := mul_pos A.hc₂ A.Q.hinv

theorem detect (p z : P) (u v : U) (w : W) :
    A.Vo (A.fp p u w) (A.fp z v w) (A.s w) ≤
      A.ro * A.Vo p z w + A.cu * dist u v ^ 2 +
      A.cy * dist (A.h p u w) (A.h z v w) ^ 2 := by
  unfold cu cy
  linarith only [A.detection p z u v w,
    mul_le_mul_of_nonneg_left (A.R.lower u v) A.hc₁.le,
    mul_le_mul_of_nonneg_left (A.Q.lower (A.h p u w) (A.h z v w)) A.hc₂.le]

def L := A.K + A.Q.forward * A.K + A.R.forward * A.K + (A.wh / A.wl)^2

private theorem scales :
    A.K ≤ A.L ∧ A.Q.forward * A.K ≤ A.L ∧ A.R.forward * A.K ≤ A.L ∧
      (A.wh / A.wl)^2 ≤ A.L := by
  have hu := mul_pos A.R.hfor A.hK
  have hy := mul_pos A.Q.hfor A.hK
  have hw := sq_nonneg (A.wh / A.wl)
  unfold L
  constructor
  · linarith only [hu, hy, hw]
  constructor
  · linarith only [hu, A.hK, hw]
  constructor <;> linarith only [A.hK, hu, hy, hw]

theorem hL : 0 < A.L := A.hK.trans_le A.scales.1

theorem plantLip (p : P) (u : U) (w v : W) :
    dist (A.fp p u w) (A.fp p u v)^2 ≤ A.L * dist w v ^ 2 :=
  (A.plantBound p u w v).trans (mul_le_mul_of_nonneg_right A.scales.1 (sq_nonneg _))

theorem targetLip (w v : W) : dist (A.px w) (A.px v)^2 ≤ A.L * dist w v ^ 2 :=
  (A.targetBound w v).trans (mul_le_mul_of_nonneg_right A.scales.1 (sq_nonneg _))

theorem exoLip (w v : W) : dist (A.s w) (A.s v)^2 ≤ A.L * dist w v ^ 2 := by
  have h : dist (A.s w) (A.s v) ≤ A.wh / A.wl * dist w v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ A.hwl, mul_comm _ A.wl]
    exact (A.lowW _ _).trans ((A.stable w v).trans (A.highW _ _))
  have hs := pow_le_pow_left₀ dist_nonneg h 2
  rw [mul_pow] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right A.scales.2.2.2 (sq_nonneg _))

theorem outLip (p z : P) (u : U) (w v : W) :
    dist (A.h p u w) (A.h z u v)^2 ≤ A.L * sqGap (p,w) (z,v) := by
  have h := (A.Q.upper (A.h p u w) (A.h z u v)).trans
    (mul_le_mul_of_nonneg_left (A.outBound p z u w v) A.Q.hfor.le)
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right A.scales.2.1
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem inputLip (w v : W) : dist (A.pu w) (A.pu v)^2 ≤ A.L * dist w v ^ 2 := by
  have h := (A.R.upper (A.pu w) (A.pu v)).trans
    (mul_le_mul_of_nonneg_left (A.inputBound w v) A.R.hfor.le)
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right A.scales.2.2.1 (sq_nonneg _))

end
end Gain.Plant

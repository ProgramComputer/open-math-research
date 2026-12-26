import RHorizon

/-! Every cut gives one linear inequality in the factor.
At a zero denominator, feasibility at the horizon prevents any obstruction. -/
noncomputable section
namespace Recharge
open Test

variable {p : Box} {d : Path} {c : ℝ} {g : Goal} {z : Test}

def num (p : Box) (g : Goal) (z : Test) (d : Path) : ℝ :=
  match g with
  | .cost => z.cost d - z.budget
  | .saving => z.cost (fun i => lowD p d i - lowV p d i)

def den (p : Box) (g : Goal) (z : Test) (d : Path) : ℝ :=
  match g with
  | .cost => z.cost (lowV p d)
  | .saving => z.budget + z.cost (fun i => lowD p d i - d i)

lemma den_nn (g : Goal) (d : Path) (h : Good p z) : 0 ≤ den p g z d := by
  cases g with
  | cost => exact h.nn (fun _ _ => opt_nn _ _)
  | saving =>
    refine add_nonneg h.budget_nn (h.nn (fun i hi => sub_nonneg.mpr ?_))
    have a := peak_at (finish p d i) hi
    rw [show finish p d i i = d i by simp [finish]] at a
    exact a

lemma ratio_iff (g : Goal) (d : Path) (h : Good p z) (hc : 1 ≤ c) :
    num p g z d ≤ c * den p g z d ↔ z.ok (fun i => d i - policy p g c d i) := by
  unfold ok
  rw [h.sub d (policy p g c d)]
  cases g with
  | cost =>
    change z.cost d - z.budget ≤ c * z.cost (lowV p d) ↔
      z.cost d - z.cost (fun i => c * lowV p d i) ≤ z.budget
    rw [h.scale]
    constructor <;> intro hh <;> linarith
  | saving =>
    let w : Path := fun i => lowD p d i - lowV p d i
    have cp := zero_lt_one.trans_le hc
    have e : policy p .saving c d = fun i => lowD p d i - c⁻¹ * w i := by
      funext i
      simp [policy,cap,lowD,lowV,w,div_eq_mul_inv,mul_comm]
    rw [e,h.sub (lowD p d) (fun i => c⁻¹ * w i),h.scale w]
    change z.cost w ≤ c * (z.budget + z.cost (fun i => lowD p d i - d i)) ↔ _
    rw [h.sub (lowD p d) d]
    field_simp
    constructor <;> intro hh <;> linarith


def factor (p : Box) (g : Goal) (d : Path) :=
  big (fun z => num p g z d / den p g z d) 1 (checks p p.n)

lemma fraction_iff (g : Goal) (d : Path) (hz : z ∈ checks p p.n) (hc : 1 ≤ c) :
    num p g z d / den p g z d ≤ c ↔ num p g z d ≤ c * den p g z d := by
  rcases (den_nn g d (good hz)).eq_or_lt with h|h
  · have a := (ratio_iff g d (good hz) (horizon_ge p)).mpr
      ((feasible_check.mp (horizon_feasible p g d)).2 z hz)
    rw [← h, mul_zero] at a
    rw [← h, div_zero, mul_zero]
    exact iff_of_true (zero_le_one.trans hc) a
  · exact div_le_iff₀ h

lemma factor_bound : factor p g d ≤ c ↔
    1 ≤ c ∧ ∀ z ∈ checks p p.n, num p g z d ≤ c * den p g z d := by
  rw [factor,big_le]
  exact ⟨fun h => ⟨h.1,fun z hz => (fraction_iff g d hz h.1).mp (h.2 z hz)⟩,
    fun h => ⟨h.1,fun z hz => (fraction_iff g d hz h.1).mpr (h.2 z hz)⟩⟩

lemma factor_iff : factor p g d ≤ c ↔ 1 ≤ c ∧ Feasible p d (policy p g c d) := by
  rw [factor_bound,feasible_check]
  exact ⟨fun h => ⟨h.1,fun i _ => cap_nn g h.1 p d i,fun z hz =>
    (ratio_iff g d (good hz) h.1).mp (h.2 z hz)⟩,fun h => ⟨h.1,fun z hz =>
    (ratio_iff g d (good hz) h.1).mpr (h.2.2 z hz)⟩⟩

lemma possible_iff : Possible p g c ↔ ∀ d, Allowed p d → factor p g d ≤ c := by
  rw [greedy_iff]
  exact ⟨fun h d hd => factor_iff.mpr ⟨h.1,(h.2.2 d hd).1⟩,fun h =>
    ⟨(factor_iff.mp (h _ (lower_allowed p))).1,policy_causal p g c,fun d hd =>
      let k := factor_iff.mp (h d hd)
      cap_performance k.1 hd k.2⟩⟩

end Recharge

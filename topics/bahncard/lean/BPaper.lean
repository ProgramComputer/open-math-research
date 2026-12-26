import BEulerClaim

/-! The quantile convention in equation (1) of the primary source. -/
noncomputable section
namespace Card

/-- Generalized inverse on [0,1]. The bills are nonnegative.
Use zero at the lower endpoint and extend constantly above one. -/
def quant (D : Fn) (u : ℝ) : ℝ :=
  sInf {z : ℝ | 0 ≤ z ∧ min u 1 ≤ D z}

def quantileRisk (m : Market) (C T : ℝ) (f : Fn) :=
  let Q := quant (billCDF m C T f)
  (area Q 1 - area Q (1-m.p))/m.p

/-- Identify risk for every policy and input, including boundary atoms. -/
def PaperClaim : Prop :=
  Result ∧ ∀ (m : Market) (C T : ℝ) (f : Fn), 0 < C → 0 < T → Law f →
    risk m C T f = quantileRisk m C T f

end Card

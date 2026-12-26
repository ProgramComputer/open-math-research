import ChangeRows

noncomputable section
namespace CellAverage
variable {n : ℕ} {f : RowFn}

theorem wave_values (l : ℕ) (x : ℝ) :
    (1-x^2)*rowVal (diffRow (diffRow (legD l))) x -
    4*x*rowVal (diffRow (legD l)) x + waveSize l * rowVal (legD l) x = 0 := by
  have e := (der_degree l).row
  rw [diff_second]
  unfold rowVal diffRow
  rw [← e.scale,← e.scale,← e.scale,← e.sub,← e.add]
  refine Eq.trans ?_ (wave_ode l (fun i => x^i))
  apply congrArg (legD l)
  funext i
  rcases i with _ | _ | i <;> simp [pow_succ] <;> ring

def wavePoly (l : ℕ) : RowFn := fun w =>
  (1/capacity l)*changeRow 1 (-2/waveSize l) (legD l) w

theorem wave_degree (l : ℕ) : RowDegree l (wavePoly l) :=
  ((der_degree l).change _ _).times _

theorem wave_value (l : ℕ) (v : ℝ) :
    rowVal (wavePoly l) v = (1/capacity l) * rowVal (legD l) (1+(-2/waveSize l)*v) :=
  congrArg (fun z => (1/capacity l)*z) (change_val (legD l) 1 (-2/waveSize l) v)

theorem wave_zero (l : ℕ) : rowVal (wavePoly l) 0 = 1 := by
  have e : rowVal (legD l) 1 = capacity l := by
    simpa only [rowVal,legD,one_pow,mul_one] using leg_derivative l
  rw [wave_value,mul_zero,add_zero,e,one_div,inv_mul_cancel₀ (capacity_pos l).ne']

theorem change_diff2 (hf : RowDegree n f) (a b x : ℝ) :
    rowVal (diffRow (diffRow (changeRow a b f))) x =
      b*(b*rowVal (diffRow (diffRow f)) (a+b*x)) := by
  rw [change_diff_eq hf,← change_diff hf.diff a b x]
  rfl

def waveOde (K : ℝ) (f : RowFn) : Prop :=
  ∀ v : ℝ, v*(1-v/K)*rowVal (diffRow (diffRow f)) v +
    2*(1-2*v/K)*rowVal (diffRow f) v + rowVal f v = 0

theorem scale_eq {K C v p q r : ℝ} (h : 0 < K)
    (e : (1-(1+-2/K*v)^2)*r - 4*(1+-2/K*v)*q + K*p = 0) :
    v*(1-v/K)*(C*(-2/K*(-2/K*r)))+2*(1-2*v/K)*(C*(-2/K*q))+ C*p = 0 := by
  calc
    _ = C/K*((1-(1+-2/K*v)^2)*r - 4*(1+-2/K*v)*q + K*p) := by field_simp;ring
    _ = 0 := by rw [e,mul_zero]

theorem scaled_ode {l : ℕ} (hl : 0 < l) : waveOde (waveSize l) (wavePoly l) := by
  intro v
  let K := waveSize l
  have hk : 0 < K := by unfold K waveSize; positivity
  rw [wave_value]
  change v*(1-v/K)*((1/capacity l)*rowVal (diffRow (diffRow (changeRow 1 (-2/K) (legD l)))) v) +
    2*(1-2*v/K)*((1/capacity l)*rowVal (diffRow (changeRow 1 (-2/K) (legD l))) v) +
    (1/capacity l)*rowVal (legD l) (1+-2/K*v) = 0
  rw [change_diff2 (der_degree l),change_diff (der_degree l)]
  exact scale_eq hk (wave_values l (1+-2/K*v))

end CellAverage

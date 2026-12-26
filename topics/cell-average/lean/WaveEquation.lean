import RowTrace

noncomputable section
namespace CellAverage

def legOperator (n : ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  (i:ℝ)*((i:ℝ)-1)*w (i-2) + ((n:ℝ)*(n+1) - (i:ℝ)*(i+1))*w i

def raiseTest (n : ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  ((n:ℝ)+i+3)/((n:ℝ)+1)*w (i+1) - (i:ℝ)/((n:ℝ)+1)*w (i-1)

theorem intertwine (n : ℕ) (w : ℕ → ℝ) :
    raiseTerm n (legOperator (n+1) w) = legOperator n (raiseTest n w) := by
  funext i
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  rcases i with _|_ | _ | i
  all_goals
    simp only [raiseTerm,raiseTest,legOperator,Nat.add_sub_cancel,Nat.reduceSubDiff,
      Nat.zero_sub,Nat.cast_succ,Nat.cast_zero]
    field_simp
    ring

theorem leg_ode (n : ℕ) (w : ℕ → ℝ) : legendre n (legOperator n w) = 0 := by
  induction n generalizing w with
  | zero => simp [legendre,legOperator]
  | succ n ih => simp only [legendre,intertwine,ih]

def waveSize (l : ℕ) := (l:ℝ)*(l+3)

theorem wave_ode (l : ℕ) (w : ℕ → ℝ) :
    legD l (fun i => (i:ℝ)*(i-1)*w (i-2) + (waveSize l - (i:ℝ)*(i+3))*w i) = 0 := by
  unfold legD
  refine Eq.trans ?_ (leg_ode (l+1) (fun i => (i:ℝ)*w (i-1)))
  congr 1
  funext i
  rcases i with _|_ | _ | i
  all_goals
    simp only [waveSize,legOperator,Nat.add_sub_cancel,Nat.reduceSubDiff,
      Nat.zero_sub,Nat.cast_succ,Nat.cast_zero]
    ring

end CellAverage

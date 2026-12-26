import LegDegrees

noncomputable section
namespace CellAverage

theorem leg_parity (n : ℕ) (w v : ℕ → ℝ)
    (h : ∀ i, i % 2 = n % 2 → w i = v i) : legendre n w = legendre n v := by
  induction n generalizing w v with
  | zero => exact h 0 rfl
  | succ n ih =>
    change legendre n (raiseTerm n w) = legendre n (raiseTerm n v)
    apply ih
    intro i e
    unfold raiseTerm
    rw [h (i+1) (by omega)]
    by_cases b : i = 0
    · simp [b]
    rw [h (i-1) (by omega)]

theorem leg_endpoint (n i : ℕ) :
    legendre n (fun j => endPt (j+i)) = endPt (n+i) := by
  have e := (leg_degree n).row.scale (endPt (n+i)) (fun _ => 1)
  rw [leg_normalized,mul_one] at e
  refine Eq.trans (leg_parity _ _ _ ?_) e
  intro j h
  simp only [endPt]
  split_ifs <;> first | rfl | omega

theorem raise_id (n i : ℕ) : raiseTerm n (fun j => (j:ℝ)) i =
    1 + (((n:ℝ)+3)/((n:ℝ)+1))*(i:ℝ) := by
  cases i with
  | zero => simp [raiseTerm]
  | succ i =>
    simp only [raiseTerm,Nat.succ_sub_one]
    push_cast
    field_simp
    ring

theorem leg_derivative (n : ℕ) : legendre (n+1) (fun j => (j:ℝ)) = capacity n := by
  induction n with
  | zero => norm_num [legendre,raiseTerm,capacity]
  | succ n ih =>
    change legendre (n+1) (raiseTerm (n+1) (fun j => (j:ℝ))) = _
    rw [show raiseTerm (n+1) (fun j => (j:ℝ)) =
      (fun i : ℕ => 1 + ((((n+1:ℕ):ℝ)+3)/(((n+1:ℕ):ℝ)+1))*(i:ℝ)) from funext (raise_id _)]
    rw [(leg_degree _).row.add,(leg_degree _).row.scale,leg_normalized,ih]
    unfold capacity
    push_cast
    field_simp
    ring

theorem der_endpoint (n i : ℕ) :
    legD n (fun j => endPt (j+i)) = endPt (n+i)*capacity n := by
  have e := (leg_degree (n+1)).row.scale (endPt (n+i)) (fun j => (j:ℝ))
  rw [leg_derivative] at e
  unfold legD
  refine Eq.trans (leg_parity _ _ _ ?_) e
  intro j h
  by_cases b : j = 0
  · simp [b]
  rw [mul_comm]
  have r : endPt (j-1+i) = endPt (n+i) := by unfold endPt;split_ifs <;> first | rfl | omega
  exact congrArg (· * (j:ℝ)) r

theorem tilted_endpoint (n i : ℕ) (h : ℝ) :
    tilted n h (fun j => endPt (j+i)) = endPt (n+i) := by
  rw [tilted,leg_endpoint,der_endpoint]
  ring

end CellAverage

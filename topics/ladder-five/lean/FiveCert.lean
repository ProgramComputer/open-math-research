import FiveData

namespace Five
open scoped BigOperators
open Ladder
noncomputable section

def csum : {n : ℕ} → (Fin n → Co) → Co
  | 0, _ => []
  | _+1, f => add (f 0) (csum (fun i => f i.succ))

theorem ev_csum (x : ℝ) {n : ℕ} (f : Fin n → Co) :
    ev x (csum f) = ∑ i, ev x (f i) := by
  induction n with
  | zero => simp [csum, ev]
  | succ n ih => rw [csum, ev_add, ih, Fin.sum_univ_succ]

def equal (a b : Co) : Bool := zeros (add a (opp b))

theorem ev_equal {a b : Co} (h : equal a b = true) (x : ℝ) : ev x a = ev x b :=
  Ladder.checked h x

def backward (i : Fin 21) : Fin 22 := ⟨20-i.val, by omega⟩

def orbitPair (i : Fin 22) : Co := csum (fun j => mul (finish j) (orbit i j))

set_option maxHeartbeats 16000000 in
theorem check_initial (i : Fin 21) :
    equal (initial i) (if i.val = 0 then [1] else orbitPair ⟨i.val-1,by omega⟩) = true := by
  fin_cases i <;> decide

set_option maxHeartbeats 16000000 in
theorem check_base :
    equal (orbitPair 20) (csum (fun i : Fin 21 => mul (lagCoeffs i) (initial ⟨20-i.val,by omega⟩))) = true := by
  decide

set_option maxHeartbeats 16000000 in
theorem check_recurrence (j : Fin 26) :
    equal (orbit 21 j) (csum (fun i => mul (lagCoeffs i) (orbit (backward i) j))) = true := by
  fin_cases j <;> decide

set_option maxHeartbeats 16000000 in
theorem check_orbit (i : Fin 21) (j : Fin 26) :
    equal (orbit i.succ j) (csum (fun k => mul (T k j) (orbit i.castSucc k))) = true := by
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 1000000 in
theorem check_orbit_zero (j : Fin 26) :
    equal (orbit 0 j) (if j.val < 2 then [1] else []) = true := by
  fin_cases j <;> decide

theorem orbit_succ (x : ℝ) (i : Fin 21) (j : Fin 26) :
    ev x (orbit i.succ j) = ∑ k, ev x (orbit i.castSucc k) * ev x (T k j) := by
  rw [ev_equal (check_orbit i j) x, ev_csum]
  simp only [ev_mul, mul_comm]

end
end Five

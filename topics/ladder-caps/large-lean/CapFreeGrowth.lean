import FreeGraph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

noncomputable section

open Polynomial

namespace CapFreeGrowth

abbrev Vec := Fin 4 → ℝ

def weights (r : Free.Row) (t : ℝ) : Vec :=
  ![r.empty.eval t, r.single.eval t, r.separate.eval t, r.joined.eval t]

def step (t : ℝ) (v : Vec) : Vec :=
  ![v 0 + 2*v 1 + v 2 + 4*v 3,
    t*v 0 + (1+t)*v 1 + v 2 + (2+2*t)*v 3,
    t^2*v 0 + 2*t*v 1 + v 2 + (1+2*t+t^2)*v 3,
    t*v 0 + 2*v 1 + (4+t)*v 3]

theorem step_weights (t : ℝ) (r : Free.Row) :
    weights (Free.advance r) t = step t (weights r t) := by
  ext i
  fin_cases i <;> simp [weights, step, Free.advance, eval_add, eval_mul, eval_pow]

theorem mon (t : ℝ) (ht : 0 ≤ t) : Monotone (step t) := by
  intro u v huv i
  have h0 := huv 0
  have h1 := huv 1
  have h2 := huv 2
  have h3 := huv 3
  fin_cases i <;> simp [step] <;> gcongr

theorem step_smul (t c : ℝ) (v : Vec) : step t (c • v) = c • step t v := by
  ext i
  fin_cases i <;> simp [step, Pi.smul_apply, smul_eq_mul] <;> ring

theorem weights_succ (t : ℝ) (n : ℕ) :
    weights (Free.row (n+1)) t = step t (weights (Free.row n) t) := by
  rw [Free.row, step_weights]

private theorem iterate_lower {t l : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) (k : ℕ)
    (h : l • weights (Free.row k) t ≤ step t (weights (Free.row k) t)) (m : ℕ) :
    l^m • weights (Free.row k) t ≤ weights (Free.row (k+m)) t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, weights_succ, pow_succ, mul_smul]
    have hmul := smul_le_smul_of_nonneg_left h (pow_nonneg hl m)
    rw [← step_smul] at hmul
    exact hmul.trans ((mon t ht) ih)

private theorem iterate_upper {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (k : ℕ)
    (hb : step t (weights (Free.row k) t) ≤ h • weights (Free.row k) t) (m : ℕ) :
    weights (Free.row (k+m)) t ≤ h^m • weights (Free.row k) t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, weights_succ, pow_succ, mul_smul]
    have hmul := smul_le_smul_of_nonneg_left hb (pow_nonneg hh m)
    rw [← step_smul] at hmul
    exact ((mon t ht) ih).trans hmul

def select (v : Vec) : ℝ := v 0 + v 3

theorem eval_row (t : ℝ) (n : ℕ) : (Free.poly (n+1)).eval t = select (weights (Free.row n) t) := by
  rw [Free.poly_row, eval_add]
  rfl

theorem free_lower {t l c : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) {k n : ℕ}
    (hkn : k+1 ≤ n) (hc : c*l^(k+1) ≤ select (weights (Free.row k) t))
    (h : l • weights (Free.row k) t ≤ step t (weights (Free.row k) t)) :
    c*l^n ≤ (Free.poly n).eval t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hm := iterate_lower ht hl k h m
  have hv := add_le_add (hm 0) (hm 3)
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add] at hv
  rw [show k+1+m = k+m+1 by omega, eval_row]
  rw [show k+m+1 = k+1+m by omega, pow_add, ← mul_assoc, mul_comm (c*l^(k+1))]
  exact (mul_le_mul_of_nonneg_left hc (pow_nonneg hl _)).trans hv

theorem free_upper {t h c : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) {k n : ℕ}
    (hkn : k+1 ≤ n) (hc : select (weights (Free.row k) t) ≤ c*h^(k+1))
    (hb : step t (weights (Free.row k) t) ≤ h • weights (Free.row k) t) :
    (Free.poly n).eval t ≤ c*h^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hm := iterate_upper ht hh k hb m
  have hv := add_le_add (hm 0) (hm 3)
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add] at hv
  rw [show k+1+m = k+m+1 by omega, eval_row]
  rw [show k+m+1 = k+1+m by omega, pow_add, ← mul_assoc, mul_comm (c*h^(k+1))]
  exact hv.trans (mul_le_mul_of_nonneg_left hc (pow_nonneg hh _))

end CapFreeGrowth

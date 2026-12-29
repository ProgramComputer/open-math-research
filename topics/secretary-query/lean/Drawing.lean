import Policy
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace Query
open Finset

theorem pq : 1 - p = q := by norm_num [p,q]
theorem pp : 0 < p := by norm_num [p]
theorem qp : 0 < q := by norm_num [q]

theorem step (m : ℕ) (f : Mask → ℝ) :
    draw p (m+1) f = p * draw p m (fun b => f (push true b)) +
      q * draw p m (fun b => f (push false b)) := by rw [draw,pq]

theorem avg_ge {m : ℕ} {f : Mask → ℝ} {c : ℝ} (h : ∀ b, c ≤ f b) : c ≤ draw p m f := by
  induction m generalizing f with
  | zero => exact h _
  | succ m ih =>
    rw [step]
    have a := mul_le_mul_of_nonneg_left (ih (f := fun b => f (push true b))
      (fun b => h _)) pp.le
    have d := mul_le_mul_of_nonneg_left (ih (f := fun b => f (push false b))
      (fun b => h _)) qp.le
    unfold p q at *
    linarith

/-- Partition all masks by the first true bit. An empty sample supplies
the terminal term. The indicators below a hit retain their original law. -/
theorem expand (m : ℕ) (f : ℕ → Mask → ℝ) :
    (draw p m fun b => f (scan m b).1 (scan m b).2) =
    (∑ r ∈ range m, p*q^r * draw p (m-(r+1)) (f r)) +
    q^m * f m (fun _ => false) := by
  induction m generalizing f with
  | zero => simp [draw,scan]
  | succ m ih =>
    rw [step,sum_range_succ']
    have tr (b : Mask) : scan (m+1) (push true b) = (0,b) := rfl
    have fl (b : Mask) : scan (m+1) (push false b) = ((scan m b).1+1,(scan m b).2) := rfl
    simp only [tr,fl, pow_zero, mul_one, Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [ih (fun r => f (r+1))]
    rw [mul_add,mul_sum]
    simp only [pow_succ]
    have swap (x y : ℝ) : q * (p*x*y) = p*(x*q)*y := by ring
    simp only [swap]
    ring

theorem eligible {n : ℕ} (t : OrderKey) (b : Mask) {r : ℕ}
    (h : ¬ (9 ≤ n ∧ (r = 6 ∨ r = 8))) :
    1 / (r:ℝ) ≤ score policy n t r b := by
  by_cases hr : r = 0
  · simp [hr,score]
  have f : ¬ (9 ≤ n ∧ r = 6) := by omega
  have g : ¬ (9 ≤ n ∧ r = 8) := by omega
  simpa only [mass,f,g,↓reduceIte] using earned n r t b (by omega)

end Query
end

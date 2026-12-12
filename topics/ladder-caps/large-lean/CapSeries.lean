import CapConvergence

noncomputable section
namespace CapSum
open Polynomial LadderMark Filter Topology

private theorem finite_summable {α : Type*} (S : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ k ∈ S, Summable (f k)) : Summable (fun n => ∑ k ∈ S, f k n) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih (fun k hk => hf k (by simp [hk])))

private theorem cv_zero : Converges (fun _ => 0) := by simp [Converges]

private theorem cv_add {p q : ℕ → ℝ[X]} (hp : Converges p) (hq : Converges q) :
    Converges (fun n => p n + q n) := by
  constructor
  · simpa only [eval_add, add_div] using hp.1.add hq.1
  · intro k
    simpa only [coeff_add, add_div] using (hp.2 k).add (hq.2 k)

theorem cv_list {α : Type*} (l : List α) (p : α → ℕ → ℝ[X]) (hp : ∀ a, Converges (p a)) :
    Converges (fun n => (l.map fun a => p a n).sum) := by
  induction l with
  | nil => exact cv_zero
  | cons a l ih => exact cv_add (hp a) ih

theorem cv_right {p : ℕ → ℝ[X]} (h : Converges p) (v : ℝ[X]) :
    Converges (fun n => p n * v) := by
  constructor
  · simpa [eval_mul, div_eq_mul_inv, mul_right_comm] using h.1.mul_right (v.eval 1)
  · intro k
    have hs (x : ℕ × ℕ) : Summable (fun n => (p n).coeff x.1 * v.coeff x.2 / 23^n) := by
      simpa only [div_eq_mul_inv,mul_right_comm] using (h.2 x.1).mul_right (v.coeff x.2)
    simpa only [coeff_mul,Finset.sum_div] using finite_summable (Finset.antidiagonal k)
      (fun x _ => hs x)

theorem Z_converges : Converges Z :=
  cv_list stages (fun s n => row n s * potential X s) (fun s => cv_right (row_converges s) _)

theorem out_converges : Converges out := by
  have h := cv_list stages (fun s n => row n s * edge X (finishWeights s))
    (fun s => cv_right (row_converges s) _)
  have he : out = fun n => dot (row n) (fun d => edge X (finishWeights d)) := funext terminal_row
  rw [he]
  exact h

def tailValue (p : ℝ[X]) (j : ℕ) : ℝ :=
  p.eval 1 - ∑ k ∈ Finset.range (j+1), p.coeff k

theorem cv_tail {p : ℕ → ℝ[X]} (h : Converges p) (j : ℕ) :
    Summable (fun n => tailValue (p n) j / 23^n) := by
  simp only [tailValue, sub_div, Finset.sum_div]
  exact h.1.sub (finite_summable (Finset.range (j+1)) (fun k _ => h.2 k))

theorem output_tail_sum (j : ℕ) : Summable (fun n => tailValue (out n) j / 23^(n+1)) := by
  simpa only [pow_succ,div_mul_eq_div_div] using (cv_tail out_converges j).div_const 23

end CapSum

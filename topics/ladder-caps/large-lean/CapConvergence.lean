import CapTelescope

noncomputable section
namespace CapSum
open LadderMark Polynomial Filter Topology

private def Bounded (p : ℝ[X]) (b : ℝ) : Prop :=
  |p.eval 1| ≤ b ∧ ∀ k, |p.coeff k| ≤ b

private theorem bounded_mono {p : ℝ[X]} {a b : ℝ} (h : Bounded p a) (hab : a ≤ b) :
    Bounded p b := ⟨h.1.trans hab, fun k => (h.2 k).trans hab⟩

private theorem bounded_add {p q : ℝ[X]} {a b : ℝ} (h : Bounded p a) (h' : Bounded q b) :
    Bounded (p+q) (a+b) := by
  constructor
  · simpa only [eval_add] using (abs_add_le _ _).trans (add_le_add h.1 h'.1)
  · intro k
    simpa only [coeff_add] using (abs_add_le _ _).trans (add_le_add (h.2 k) (h'.2 k))

private theorem bounded_sum {ι : Type*} (l : List ι) (f : ι → ℝ[X]) (b : ι → ℝ)
    (h : ∀ i, Bounded (f i) (b i)) : Bounded (l.map f).sum (l.map b).sum := by
  induction l with
  | nil => simp [Bounded]
  | cons i l ih => exact bounded_add (h i) ih

private theorem weighted {p : ℝ[X]} {b : ℝ} (h : Bounded p b) (w : Weight) :
    Bounded (C ((-1 : ℝ)^w.2) * X^w.1 * p) b := by
  constructor
  · simpa [eval_mul, eval_pow, abs_mul, abs_pow] using h.1
  · intro k
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul]
    simp only [abs_pow, abs_neg, abs_one, one_pow,one_mul]
    split
    · apply h.2
    · simpa using (abs_nonneg (p.eval 1)).trans h.1

private theorem many {p : ℝ[X]} {b : ℝ} (h : Bounded p b) (ws : List Weight) :
    Bounded ((ws.map fun w => C ((-1:ℝ)^w.2)*X^w.1*p).sum) (ws.length*b) := by
  convert bounded_sum ws _ (fun _ => b) (weighted h) using 1
  simp

private theorem start_card (s : Stage) : (startWeights s).length ≤ 2 := by
  cases s <;> rename_i a <;> cases a <;> decide

private theorem col_card (s : Stage) :
    (stages.map fun d => (stepWeights d s).length).sum ≤ 22 := by
  cases s <;> rename_i a <;> cases a <;> decide

private theorem bounded_row (n : ℕ) (s : Stage) : Bounded (row n s) (2*22^n) := by
  induction n generalizing s with
  | zero =>
    have hon : Bounded 1 1 := by simp [Bounded, coeff_one]; intro k; split <;> norm_num
    have hs := many hon (startWeights s)
    simp only [mul_one] at hs
    apply bounded_mono (p := row 0 s) hs
    simpa using (show ((startWeights s).length : ℝ) ≤ 2 by exact_mod_cast start_card s)
  | succ n ih =>
    have h := bounded_sum stages _ _ (fun d => many (ih d) (stepWeights d s))
    apply bounded_mono (p := row (n+1) s) h
    rw [List.sum_map_mul_right]
    have hc : (stages.map (fun d => ((stepWeights d s).length : ℝ))).sum ≤ 22 := by
      have castSum (ws : List Stage) :
          (ws.map (fun d => ((stepWeights d s).length : ℝ))).sum =
          ((ws.map (fun d => (stepWeights d s).length)).sum : ℕ) := by
        induction ws with
        | nil => simp
        | cons x xs ih => simp [ih]
      rw [castSum]
      exact_mod_cast col_card s
    calc
      _ ≤ 22*(2*22^n) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [pow_succ]; ring

private theorem geometric {f : ℕ → ℝ} {M : ℝ} (h : ∀ i, |f i| ≤ M*22^i) :
    Summable (fun i => f i / 23^i) := by
  have hgeo := summable_geometric_of_norm_lt_one (show ‖(22/23:ℝ)‖ < 1 by norm_num)
  apply (hgeo.mul_left M).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<23^n),div_pow]
  have hh := div_le_div_of_nonneg_right (h n) (by positivity : (0:ℝ) ≤ 23^n)
  simpa only [mul_div_assoc] using hh

/-- Discounted absolute convergence of every coefficient and of evaluation at one. -/
def Converges (p : ℕ → ℝ[X]) : Prop :=
  Summable (fun n => (p n).eval 1 / 23^n) ∧
    ∀ k, Summable (fun n => (p n).coeff k / 23^n)

theorem row_converges (s : Stage) : Converges (fun n => row n s) :=
  ⟨geometric (fun n => (bounded_row n s).1), fun k => geometric (fun n => (bounded_row n s).2 k)⟩

end CapSum

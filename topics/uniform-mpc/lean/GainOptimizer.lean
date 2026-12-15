import GainExample
import Mathlib.Tactic.Linarith

/-! First moves forced by finite-horizon optimality in the scalar example.
Both statements hold for every minimizing plan. -/
namespace Gain.Example

private theorem cost_nonneg (n : ℕ) (x : State) (u : ℕ → Input) :
    0 ≤ cost step loss n x u := by
  induction n generalizing x u with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (ih _ _)

private theorem cost_off (n : ℕ) :
    cost step loss n (0,0) (fun _ => off) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cost, show step (0,0) off = (0,0) by simp [step, signal, fp, off], ih]
    norm_num [loss, output, feed, ref, off]

theorem first_zero (n : ℕ) (u : ℕ → Input) (hu : minimizes step loss (n+1) (0,0) u) :
    (u 0 : ℝ) = 0 := by
  have h := hu (fun _ => off)
  rw [cost_off, cost] at h
  norm_num [loss, output, feed, ref] at h
  apply sq_eq_zero_iff.mp
  exact le_antisymm (le_trans (le_add_of_nonneg_right (cost_nonneg _ _ _)) h) (sq_nonneg _)

/-- Along a common control tail, the plant gap halves while the signal doubles.
The product of gap and signal therefore contributes the same amount at every stage. -/
private theorem cost_diff (n : ℕ) (p q w : ℝ) (hp : p ≤ q) (hq : q ≤ 2) (hw : 0 ≤ w)
    (u : ℕ → Input) :
    cost step loss n (q,w) u - cost step loss n (p,w) u ≤ (q-p) * (8 - 2*n*w) := by
  induction n generalizing p q w u with
  | zero =>
    simp only [cost, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    exact mul_nonneg (sub_nonneg.mpr hp) (by norm_num)
  | succ n ih =>
    have hs : signal w = 2*w := max_eq_right (by linarith only [hw])
    have ht := ih (fp p (u 0)) (fp q (u 0)) (2*w)
      (by unfold fp; linarith only [hp])
      (by unfold fp; linarith only [hq, (u 0).property.2])
      (by linarith only [hw]) (fun k => u (k+1))
    have hl : loss (q,w) (u 0) - loss (p,w) (u 0) ≤ (q-p) * (4 - 2*w) := by
      simp only [loss, output]
      linarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 4 - (q+p) by
        linarith only [hp,hq])]
    simp only [cost, step, hs, Nat.cast_succ]
    unfold fp at ht ⊢
    linarith only [ht,hl]

/-- Replacing the first control by the upper endpoint costs at most twice
the increment immediately and saves at least four times it over the tail. -/
theorem first_full (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (hm : (n : ℝ)*d = 3)
    (u : ℕ → Input) (hu : minimizes step loss (n+1) (0,d) u) : (u 0 : ℝ) = 1 := by
  have ha : (u 0 : ℝ) ≤ 1 := (u 0).property.2
  let v := fun k => u (k+1)
  have h := hu (fun k => Nat.casesOn (motive := fun _ => Input) k full v)
  rw [cost, cost] at h
  change loss (0,d) (u 0) + cost step loss n (step (0,d) (u 0)) v ≤
    loss (0,d) full + cost step loss n (step (0,d) full) v at h
  have hs : signal d = 2*d := max_eq_right (by linarith only [hd])
  have hf : feed d = 0 := by norm_num [feed, ref, min_eq_right hd]
  simp only [step, fp, zero_div, zero_add, hs, loss, hf, sub_zero, full] at h
  have ht := cost_diff n (u 0) 1 (2*d) ha (by norm_num) (by linarith only [hd]) v
  rw [show 8 - 2*(n : ℝ)*(2*d) = -4 by linarith only [hm]] at ht
  linarith only [h, ht, ha, sq_nonneg (1 - (u 0 : ℝ))]

#print axioms first_zero
#print axioms first_full

end Gain.Example

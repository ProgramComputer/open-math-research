import KBase
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Uniform control of the infinite tail

For a fixed stage, dividing the cell by the highest allowed power of the
lag gives the top coefficient in the limit. The radius may vary at the
same time. This gives one neighborhood for all sufficiently large lags.
-/

open Polynomial Filter
open scoped Topology
noncomputable section
namespace Threshold

private theorem cell_step (r : ℝ) (i j : ℕ) (q : ℝ[X]) :
    cell r i (j+1) q = cell r i j q - r⁻¹ * cell r i j (derivative q) := by
  have h : T r q = q + (-r⁻¹) • derivative q := by
    rw [T, ← C_mul', map_neg, neg_mul, sub_eq_add_neg]
  rw [show cell r i (j+1) q = cell r i j (T r q) from rfl,
    h, cell_add, cell_smul, neg_mul, sub_eq_add_neg]

set_option maxHeartbeats 900000 in
theorem cell_lim {α : Type*} {l : Filter α} {t : α → ℝ} {r : ℝ} (hr : 0 < r)
    (ht : Tendsto t l (𝓝 r)) (i j : ℕ) (q : ℝ[X]) :
    Tendsto (fun a => cell (t a) i j q) l (𝓝 (cell r i j q)) := by
  induction j generalizing q with
  | zero => simp only [cell_zero_stage]; exact tendsto_const_nhds
  | succ j ih =>
    simp only [cell_step]
    exact (ih q).sub ((ht.inv₀ hr.ne').mul (ih (derivative q)))

theorem scaled_lim {α : Type*} {l : Filter α} {t : α → ℝ} {r : ℝ} (hr : 0 < r)
    (ht : Tendsto t l (𝓝 r)) {x : α → ℕ} (hx : Tendsto x l atTop)
    (j p : ℕ) (q : ℝ[X]) (hd : q.natDegree ≤ p) :
    Tendsto (fun a => cell (t a) (x a) j q / (x a : ℝ)^p) l (𝓝 (q.coeff p)) := by
  induction j generalizing q with
  | zero =>
    have hreal : Tendsto (fun a => (x a : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hx
    rcases hd.eq_or_lt with eq | lt
    · subst p
      exact q.tendsTo_atTop_div_nhds_leadingCoeff.comp hreal
    · have deg : q.degree < (X ^ p : ℝ[X]).degree := by
        rw [degree_X_pow]
        exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast lt)
      rw [coeff_eq_zero_of_natDegree_lt lt]
      simpa only [Function.comp_def, eval_pow, eval_X, cell_zero_stage] using
        (div_tendsto_atTop_zero_of_degree_lt deg).comp hreal
  | succ j ih =>
    have hq := ih q hd
    have hdq := ih (derivative q) ((natDegree_derivative_le q).trans (by omega))
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (show q.natDegree < p+1 by omega),
      zero_mul] at hdq
    simpa only [cell_step, sub_div, mul_div_assoc, mul_zero, sub_zero] using
      hq.sub ((ht.inv₀ hr.ne').mul hdq)
end Threshold

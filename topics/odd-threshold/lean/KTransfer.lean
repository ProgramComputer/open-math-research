import KPolynomial
import KBasis
import KSolution

/-!
# From Ketcheson's polynomial formulation to LP 1 and back

The first two lemmas check the normalization of the order equations and
the use of one endpoint for absolute monotonicity. The remaining steps
assemble the single-polynomial Taylor identities over the full history,
including the constant row, and transfer the optimal value.
-/

noncomputable section

namespace Threshold
open Polynomial Finset

/-- Multiply the order equation (2.19) by `q!` to clear denominators.
Row zero is the constant coefficient in (2.17), i.e. consistency. -/
private def scaledRow {k : ℕ} (ψ : Fin k → ℝ[X]) (q : ℕ) : ℝ :=
  ∑ i : Fin k, ∑ l ∈ Finset.range (q + 1),
    (q.choose l : ℝ) * ((k : ℝ) - (↑(i.val + 1) : ℝ)) ^ (q - l) *
      ((l.factorial : ℝ) * (ψ i).coeff l)

/-- A tuple of stability polynomials of degree at most `s`, satisfying the
order equations through `p` and absolutely monotone at `-r`. Derivative order
zero tests the values of the polynomials themselves. -/
private def ScaledFeasible (s k p : ℕ) (r : ℝ) : Prop :=
  ∃ ψ : Fin k → ℝ[X], (∀ i, (ψ i).natDegree ≤ s) ∧
    (∀ i (j : ℕ), 0 ≤ ((derivative^[j]) (ψ i)).eval (-r)) ∧
    ∀ q : ℕ, q ≤ p → scaledRow ψ q = (k : ℝ) ^ q

/-- The unscaled coefficient equation in (2.19), including the constant row
from (2.17), is equivalent to the corresponding row of `ScaledFeasible`. -/
private lemma scaledRow_iff {k : ℕ} (ψ : Fin k → ℝ[X]) (q : ℕ) :
    scaledRow ψ q = (k : ℝ) ^ q ↔
      (∑ i : Fin k, ∑ l ∈ range (q + 1), (ψ i).coeff l *
        ((k : ℝ) - (↑(i.val + 1) : ℝ)) ^ (q - l) / (q - l).factorial) =
        (k : ℝ) ^ q / q.factorial := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  apply iff_of_eq
  congr 1
  rw [scaledRow, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun l hl => ?_
  have h : (q.choose l : ℝ) * l.factorial * (q - l).factorial = q.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hl))
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ← h]
  ring

/-- Definition 3.2.1 leaves the left endpoint open. A polynomial that is
nonnegative on this interval is nonnegative at the endpoint by continuity. -/
private lemma left_nonneg {r : ℝ} (hr : 0 < r) (f : ℝ[X])
    (h : ∀ x : ℝ, -r < x → x ≤ 0 → 0 ≤ f.eval x) : 0 ≤ f.eval (-r) := by
  have hc : Continuous fun x : ℝ => f.eval x := by
    simp only [eval_eq_sum_range]
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_pow _)
  have hs : Set.Ioc (-r) 0 ⊆ {x : ℝ | 0 ≤ f.eval x} := fun _ hx => h _ hx.1 hx.2
  have hcl := closure_minimal hs (isClosed_le continuous_const hc)
  rw [closure_Ioc (neg_lt_zero.mpr hr).ne] at hcl
  exact hcl (Set.left_mem_Icc.mpr (neg_lt_zero.mpr hr).le)

/-- Taylor expansion extends derivative nonnegativity at the left endpoint
to the whole interval. Clearing the order denominators preserves each row. -/
private lemma scaled_iff_polyFeasible {s k p : ℕ} {r : ℝ} (hr : 0 < r) :
    ScaledFeasible s k p r ↔ PolyFeasible s k p r := by
  constructor
  · rintro ⟨ψ, hd, hm, ho⟩
    exact ⟨ψ, hd, fun i _ hx _ => derivatives_nonneg_of_left (hm i) hx.le,
      fun q hq => (scaledRow_iff ψ q).mp (ho q hq)⟩
  · rintro ⟨ψ, hd, hm, ho⟩
    exact ⟨ψ, hd, fun i j =>
      left_nonneg hr (derivative^[j] (ψ i)) (fun x hx hx' => hm i x hx hx' j),
      fun q hq => (scaledRow_iff ψ q).mpr (ho q hq)⟩

/-- Substitute (4.7) once for each lag and exchange the two finite sums.
The resulting entries are exactly those of the matrix (4.13c). -/
private lemma scaledRow_eq_sum {s k : ℕ} {r : ℝ} (ψ : Fin k → ℝ[X])
    (γ : Fin k × Fin (s + 1) → ℝ)
    (hc : ∀ i (l : ℕ), (l.factorial : ℝ) * (ψ i).coeff l =
      ∑ j : Fin (s + 1), γ (i, j) * ((∏ t ∈ range l, ((j.val : ℝ) - t)) / r ^ l))
    (q : ℕ) :
    scaledRow ψ q = ∑ a, γ a * orderEntry k (a.1.val + 1) a.2.val q r := by
  rw [scaledRow, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [hc, orderEntry, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  ring

private lemma constant_row (k i j : ℕ) (r : ℝ) : orderEntry k i j 0 r = 1 := by
  simp [orderEntry]

/-- Polynomial tuples and LP 1 admit precisely the same positive radii. -/
theorem polyFeasible_iff_lp {s k p : ℕ} {r : ℝ} (hr : 0 < r) :
    PolyFeasible s k p r ↔ LP s k p r := by
  rw [← scaled_iff_polyFeasible hr]
  constructor
  · rintro ⟨ψ, hd, hm, ho⟩
    obtain ⟨w, hw⟩ := Classical.axiomOfChoice fun i => basis_forward hr (hd i) (hm i)
    let γ : Fin k × Fin (s + 1) → ℝ := fun a => w a.1 a.2
    have rows := scaledRow_eq_sum (r := r) ψ γ (fun i => (hw i).2)
    refine ⟨γ, fun a => (hw a.1).1 a.2, ?_, fun q _ hq => (rows q).symm.trans (ho q hq)⟩
    simpa only [constant_row, mul_one, pow_zero] using (rows 0).symm.trans (ho 0 (Nat.zero_le p))
  · rintro ⟨γ, hγ, h1, ho⟩
    obtain ⟨ψ, hψ⟩ := Classical.axiomOfChoice fun i : Fin k =>
      basis_reverse (γ := fun j => γ (i, j)) hr (fun j => hγ (i, j))
    refine ⟨ψ, fun i => (hψ i).1, fun i => (hψ i).2.1, ?_⟩
    intro q hq
    rw [scaledRow_eq_sum (r := r) ψ γ (fun i => (hψ i).2.2)]
    cases q with
    | zero => simpa only [constant_row, mul_one, pow_zero] using h1
    | succ q => exact ho _ (Nat.succ_pos q) hq

/-- The sets defining the two suprema agree, even if zero is their only member. -/
theorem polyR_eq_R (s k p : ℕ) : polyR s k p = R s k p := by
  unfold polyR R
  apply congrArg sSup
  apply congrArg (insert (0 : ℝ))
  exact Set.ext fun _ => and_congr_right fun hr => polyFeasible_iff_lp hr

/-- Ketcheson's Conjecture 4.5.1, in terms of the stability polynomials. -/
theorem polynomialStabilization : PolyClaim := by
  intro s n hs
  obtain ⟨k₀, hk₀, h⟩ := stabilization s n hs
  refine ⟨k₀, hk₀, fun k hk => ?_⟩
  rw [polyR_eq_R, polyR_eq_R, h k hk]

end Threshold

#print axioms Threshold.polynomialStabilization

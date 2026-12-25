import KLinear
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reducing the degree of a weak separator

Extract a root of the odd-degree factor remaining after division by `X`.
A root strictly below one allows direct induction on the stage. When the
first root is one, the sign on its left determines the first nonzero stage.
-/

noncomputable section
open Polynomial Filter
open scoped Topology

namespace Threshold

private theorem eval_continuous (q : ℝ[X]) : Continuous fun x => q.eval x := by
  simp only [eval_eq_sum]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_pow _)

/-- An odd-degree polynomial with positive leading coefficient is negative
arbitrarily far to the left. Thus every nonnegative value has a root on
or to its left. -/
private theorem root_before {h : ℝ[X]} (hl : 0 < h.leadingCoeff)
    (ho : Odd h.natDegree) {x : ℝ} (hx : 0 ≤ h.eval x) :
    ∃ a, a ≤ x ∧ h.eval a = 0 := by
  have ht := tendsTo_atBot_div_nhds_one (leadingCoeff_ne_zero.mp hl.ne')
  obtain ⟨y, hy, hy0, hyx⟩ := ((ht.eventually (lt_mem_nhds zero_lt_one)).and
    ((eventually_lt_atBot (0 : ℝ)).and (eventually_le_atBot x))).exists
  have hd := mul_neg_of_pos_of_neg hl (ho.pow_neg hy0)
  have hf : h.eval y < 0 := ((div_pos_iff.mp hy).resolve_left (fun hp => hd.not_gt hp.2)).1
  obtain ⟨a, ha, hroot⟩ := intermediate_value_Icc hyx (eval_continuous h).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (h.eval y) (h.eval x) from ⟨hf.le, hx⟩)
  exact ⟨a, ha.2, hroot⟩

/-- At one, removing a factor `X - 1` shifts the stage and reverses the sign. -/
private theorem cell_at_one (r : ℝ) (j : ℕ) (u : ℝ[X]) :
    cell r 1 (j + 1) ((X - C 1) * u) =
      ((j : ℝ) + 1) * r⁻¹ * cell r 1 j (-u) := by
  rw [cell_linear, Nat.cast_one, ← neg_one_smul ℝ u, cell_smul]
  ring

/-- If a polynomial is nonnegative just to the left of one, its first
nonzero stage at one is positive. Earlier stages need only satisfy the
reverse weak inequality. -/
private theorem endpoint_sign {r : ℝ} (hr : 0 < r)
    {g : ℝ[X]} (hleft : ∀ x : ℝ, 0 < x → x < 1 → 0 ≤ g.eval x)
    (j : ℕ) (hprev : ∀ k < j, cell r 1 k g ≤ 0) :
    0 ≤ cell r 1 j g := by
  have endpoint {p : ℝ[X]} (hp : ∀ x : ℝ, 0 < x → x < 1 → 0 ≤ p.eval x) : 0 ≤ p.eval 1 := by
    have hlim : Tendsto (fun x => p.eval x) (𝓝[<] 1) (𝓝 (p.eval 1)) :=
      (eval_continuous p).continuousWithinAt
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact hp x hx.1 hx.2
  induction j generalizing g with
  | zero => simpa using endpoint hleft
  | succ j ih =>
    have hzero : g.eval 1 = 0 := by
      apply le_antisymm _ (endpoint hleft)
      simpa using hprev 0 (Nat.succ_pos j)
    obtain ⟨u, rfl⟩ := dvd_iff_isRoot.mpr (show g.IsRoot 1 from hzero)
    rw [cell_at_one]
    refine mul_nonneg (by positivity) (ih (g := -u) ?_ ?_)
    · intro x hx hx1
      apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hx1)
      rw [show (1 - x) * (-u).eval x = ((X - C 1) * u).eval x by
        rw [eval_mul, eval_sub, eval_X, eval_C, eval_neg]
        ring]
      exact hleft x hx hx1
    · intro k hk
      have hk' := hprev (k + 1) (Nat.succ_lt_succ hk)
      rw [cell_at_one] at hk'
      exact nonpos_of_mul_nonpos_right hk' (by positivity)

private theorem cell_after_root {s i : ℕ} {r a : ℝ} {g : ℝ[X]} (hr : 0 < r)
    (hw : Weak s r ((X - C a) * g)) (hi : 1 ≤ i) (hai : a < i)
    (j : ℕ) (hj : j ≤ s) : 0 ≤ cell r i j g := by
  induction j with
  | zero =>
    have h := hw.2 i hi 0 hj
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hai)
    simpa using h
  | succ j ih =>
    have h := hw.2 i hi (j + 1) hj
    rw [cell_linear] at h
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hai)
    exact le_trans (mul_nonneg (by positivity) (ih (Nat.le_of_succ_le hj))) (sub_nonneg.mp h)

/-- A factor strictly below one can be removed at every lag. For a factor
at one the additional sign assumption handles the exceptional lag. -/
private theorem weak_of_factor {s : ℕ} {r a : ℝ} {g : ℝ[X]} (hr : 0 < r)
    (hw : Weak s r ((X - C a) * g)) (ha : a ≤ 1) (hg : g.eval 0 = 0)
    (hleft : a = 1 → ∀ x : ℝ, 0 < x → x < 1 → ((X - C a) * g).eval x ≤ 0) :
    Weak s r g := by
  refine ⟨hg, ?_⟩
  intro i hi j hj
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  rcases (ha.trans hi').lt_or_eq with hlt | heq
  · exact cell_after_root hr hw hi hlt j hj
  have ha1 := le_antisymm ha (hi'.trans heq.ge)
  have hi1 : i = 1 := by exact_mod_cast heq.symm.trans ha1
  subst i
  rw [ha1] at hw hleft
  refine endpoint_sign hr ?_ j ?_
  · intro x hx hx1
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hx1)
    rw [← neg_sub x 1, neg_mul, neg_nonneg]
    simpa using hleft rfl x hx hx1
  · intro k hk
    have h := hw.2 1 le_rfl (k + 1) (le_trans hk hj)
    rw [cell_linear, Nat.cast_one, sub_self, zero_mul, zero_sub, neg_nonneg] at h
    exact nonpos_of_mul_nonpos_right h (by positivity)

/-- Drop one degree while preserving the weak inequalities. First remove
the prescribed factor `X`, so that the root selected for division can
itself be zero without violating the condition at the origin. -/
theorem reduce_even {s : ℕ} {r : ℝ} {q : ℝ[X]} (hr : 0 < r) (hw : Weak s r q)
    (hl : 0 < q.leadingCoeff) (he : Even q.natDegree) :
    ∃ g : ℝ[X], Weak s r g ∧ 0 < g.leadingCoeff ∧ g.natDegree + 1 = q.natDegree := by
  obtain ⟨h, hq⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero q).trans hw.1)
  have hhl : 0 < h.leadingCoeff := by simpa [hq, leadingCoeff_mul] using hl
  have ho : Odd h.natDegree := by
    rw [hq, natDegree_X_mul (leadingCoeff_ne_zero.mp hhl.ne'), Nat.even_iff] at he
    rw [Nat.odd_iff]
    omega
  have h1 : 0 ≤ h.eval 1 := by simpa [hq] using hw.2 1 le_rfl 0 (Nat.zero_le s)
  -- Prefer a root strictly below one, if one exists.
  obtain ⟨a, ha, hroot, hleft⟩ :
      ∃ a : ℝ, a ≤ 1 ∧ h.eval a = 0 ∧ (a = 1 → ∀ x < (1 : ℝ), h.eval x ≤ 0) := by
    by_cases hx : ∃ x < (1 : ℝ), 0 ≤ h.eval x
    · obtain ⟨x, hx1, hx⟩ := hx
      obtain ⟨a, ha, hroot⟩ := root_before hhl ho hx
      have ha1 := ha.trans_lt hx1
      exact ⟨a, ha1.le, hroot, fun heq => (ha1.ne heq).elim⟩
    · obtain ⟨a, ha, hroot⟩ := root_before hhl ho h1
      exact ⟨a, ha, hroot, fun _ x hx1 => le_of_not_gt fun hp => hx ⟨x, hx1, hp.le⟩⟩
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr (show h.IsRoot a from hroot)
  have hfactor : q = (X - C a) * (X * u) := by rw [hq, hu, mul_left_comm]
  have hgl : 0 < (X * u).leadingCoeff := by
    rw [hfactor, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at hl
    exact hl
  refine ⟨X * u, ?_, hgl, ?_⟩
  · apply weak_of_factor hr (hfactor ▸ hw) ha (by simp)
    intro ha1 x hx hx1
    rw [← hfactor, hq, eval_mul, eval_X]
    exact mul_nonpos_of_nonneg_of_nonpos hx.le (hleft ha1 x hx1)
  · rw [hfactor, natDegree_mul (X_sub_C_ne_zero a) (leadingCoeff_ne_zero.mp hgl.ne'),
      natDegree_X_sub_C, add_comm]

end Threshold

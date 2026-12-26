import GQuestion
import KBase
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Fin

/-!
# Implicit order conditions and polynomial tests

A nonzero polynomial with a double root at zero can certify a uniform
upper bound on the implicit coefficient. In the other direction, a positive
quadrature formula for the transformed polynomials supplies a method.
-/

noncomputable section

namespace Threshold

open Polynomial Finset

/-- Add zero coefficients at the extra lags. -/
theorem Implicit.pad {k l d : ℕ} {r : ℝ} (h : Implicit k d r) (hkl : k ≤ l) :
    Implicit l d r := by
  obtain ⟨α, β, b, hb, hab, hm⟩ := h
  let e : Fin k → Fin l := fun i => i.castLE hkl
  refine ⟨fun j => ∑ i, if e i = j then α i else 0,
    fun j => ∑ i, if e i = j then β i else 0, b, hb, ?_, ?_⟩
  · intro j
    constructor
    · refine sum_nonneg fun i _ => ?_
      split
      · exact (hab i).1
      · exact le_rfl
    · rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      split
      · exact (hab i).2
      · exact (mul_zero r).le
  · intro f hf
    simp only [sum_mul, ite_mul, zero_mul, sum_sub_distrib]
    rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset (Fin k)))]
    simpa [e, sum_sub_distrib] using hm f hf

/-- Restrict the order conditions to a smaller polynomial space. -/
theorem Implicit.lower_order {k d e : ℕ} {r : ℝ} (h : Implicit k d r) (hed : e ≤ d) :
    Implicit k e r := by
  obtain ⟨α, β, b, hb, hab, hm⟩ := h
  exact ⟨α, β, b, hb, hab, fun f hf => hm f (hf.trans hed)⟩

/-- At a lag, the order expression splits into two nonnegative terms.
When the coefficient is strictly above the test radius, equality forces
each datum with a nonzero weight to vanish. -/
private lemma lag_bound {r t a b x y : ℝ} (hr : 0 < r) (hrt : r < t)
    (hb : 0 ≤ b) (hab : t*b ≤ a) (hx : 0 ≤ x) (hg : 0 ≤ x - r⁻¹*y) :
    0 ≤ a*x - b*y ∧ (a*x - b*y = 0 →
    ((a ≠ 0 ∨ b ≠ 0) → x = 0) ∧ (b ≠ 0 → y = 0)) := by
  have hdiff : r*b ≤ a := (mul_le_mul_of_nonneg_right hrt.le hb).trans hab
  have hsplit : a*x - b*y = (a-r*b)*x + b*(r*(x-r⁻¹*y)) := by
    rw [mul_sub r, mul_inv_cancel_left₀ hr.ne']
    ring
  have hu := mul_nonneg (sub_nonneg.mpr hdiff) hx
  have hv := mul_nonneg hb (mul_nonneg hr.le hg)
  refine ⟨hsplit.symm ▸ add_nonneg hu hv, ?_⟩
  intro he
  have hvalue : (a ≠ 0 ∨ b ≠ 0) → x = 0 := by
    intro hs
    have hh : r*b < a := by
      rcases hb.eq_or_lt with h | h
      · have ha : a ≠ 0 := hs.resolve_right (not_not.mpr h.symm)
        rw [← h, mul_zero] at hdiff ⊢
        exact lt_of_le_of_ne hdiff ha.symm
      · exact (mul_lt_mul_of_pos_right hrt h).trans_le hab
    have hz : (a-r*b)*x = 0 := le_antisymm (by rw [hsplit] at he; linarith) hu
    exact (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hh).ne'
  refine ⟨hvalue, fun h => ?_⟩
  rw [hvalue (.inr h), mul_zero, zero_sub, neg_eq_zero] at he
  exact (mul_eq_zero.mp he).resolve_left h

/-- At each positive lag, all the data seen by the formula are zero. -/
private def Vanishes {k : ℕ} (α β : Fin k → ℝ) (q : ℝ[X]) : Prop :=
  ∀ i : Fin k, ((α i ≠ 0 ∨ β i ≠ 0) → q.eval (↑(i.val+1) : ℝ) = 0) ∧
    (β i ≠ 0 → (derivative q).eval (↑(i.val+1) : ℝ) = 0)

/-- Dividing by the coordinate preserves vanishing at the positive lags.
The last division gives two admissible tests, one with a simple root at
zero and the other with no root there. -/
private lemma strip {k d : ℕ} {α β : Fin k → ℝ} {q : ℝ[X]}
    (hne : q ≠ 0) (hd : q.natDegree ≤ d) (hz : q.eval 0 = 0) (hv : Vanishes α β q) :
    ∃ f : ℝ[X], f ≠ 0 ∧ f.natDegree + 1 ≤ d ∧ f.eval 0 ≠ 0 ∧
      Vanishes α β f ∧ Vanishes α β (X*f) := by
  induction d using Nat.strong_induction_on generalizing q with
  | ind d ih =>
    obtain ⟨f, hq⟩ := dvd_iff_isRoot.mpr (show q.IsRoot 0 from hz)
    rw [map_zero, sub_zero] at hq
    subst q
    have hf : f ≠ 0 := fun h => hne (by rw [h, mul_zero])
    rw [natDegree_X_mul hf] at hd
    have hvf : Vanishes α β f := by
      intro i
      have hi : (↑(i.val+1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos i.val)).ne'
      have hval : (α i ≠ 0 ∨ β i ≠ 0) → f.eval (↑(i.val+1) : ℝ) = 0 := by
        intro ha
        have h := (hv i).1 ha
        rw [eval_mul, eval_X] at h
        exact (mul_eq_zero.mp h).resolve_left hi
      refine ⟨hval, fun hb => ?_⟩
      have h := (hv i).2 hb
      rw [derivative_mul, derivative_X, one_mul, eval_add, hval (.inr hb), zero_add,
        eval_mul, eval_X] at h
      exact (mul_eq_zero.mp h).resolve_left hi
    by_cases hz' : f.eval 0 = 0
    · obtain ⟨g, hg, hgd, hgz, hgv, hxgv⟩ := ih f.natDegree hd hf le_rfl hz' hvf
      exact ⟨g, hg, hgd.trans (Nat.le_of_lt hd), hgz, hgv, hxgv⟩
    · exact ⟨f, hf, hd, hz', hvf, hv⟩

/-- A grid test with a double zero at the origin bounds the coefficient
of every implicit formula, independently of its history length. -/
theorem implicit_upper {r t : ℝ} {k d : ℕ} {q : ℝ[X]} (hr : 0 < r) (hne : q ≠ 0)
    (hd : q.natDegree ≤ d) (hz : q.eval 0 = 0) (hz' : (derivative q).eval 0 = 0)
    (hg : ∀ i : ℕ, 0 ≤ (T r q).eval (i:ℝ)) (hq : ∀ i : ℕ, 0 ≤ q.eval (i:ℝ))
    (h : Implicit k d t) : t ≤ r := by
  by_contra! hrt
  obtain ⟨α, β, b, _, hab, hm⟩ := h
  have hl (i : Fin k) := lag_bound hr hrt (hab i).1 (hab i).2 (hq (i.val+1))
    (y := (derivative q).eval (↑(i.val+1) : ℝ)) (by
      simpa only [T, eval_sub, eval_mul, eval_C] using hg (i.val+1))
  have he := hm q hd
  rw [hz, hz', mul_zero, add_zero] at he
  have hv : Vanishes α β q := by
    have hzsum := (sum_eq_zero_iff_of_nonneg (fun i _ => (hl i).1)).mp he
    exact fun i => (hl i).2 (hzsum i (mem_univ i))
  have hdata (f : ℝ[X]) (hf : f.natDegree ≤ d) (hfz : Vanishes α β f) :
      f.eval 0 + b * (derivative f).eval 0 = 0 := by
    rw [← hm f hf]
    refine sum_eq_zero fun i _ => ?_
    have ha : α i * f.eval (↑(i.val+1) : ℝ) = 0 := by
      by_cases h : α i = 0
      · rw [h, zero_mul]
      · rw [(hfz i).1 (.inl h), mul_zero]
    have hb : β i * (derivative f).eval (↑(i.val+1) : ℝ) = 0 := by
      by_cases h : β i = 0
      · rw [h, zero_mul]
      · rw [(hfz i).2 h, mul_zero]
    rw [ha, hb, sub_self]
  obtain ⟨f, hf, hfd, hfz, hvf, hxvf⟩ := strip hne hd hz hv
  have hxf := hdata (X*f) (by rw [natDegree_X_mul hf]; exact hfd) hxvf
  have hb : b = 0 := by
    simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul,
      zero_add, add_zero] at hxf
    exact (mul_eq_zero.mp hxf).resolve_right hfz
  have hh := hdata f (Nat.le_of_succ_le hfd) hvf
  rw [hb, zero_mul, add_zero] at hh
  exact hfz hh

/-- A positive quadrature formula for the transformed polynomials yields
an implicit formula. Isolate the current derivative at lag zero and divide
the other weights by their total mass. -/
theorem implicit_lower {r : ℝ} {k d : ℕ} (hr : 0 < r) (hd : 1 ≤ d)
    (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
    (hm : ∀ f : ℝ[X], f.natDegree ≤ d →
      (∑ i, w i * (T r f).eval (i.val:ℝ)) = f.eval 0) : Implicit k d r := by
  cases k with
  | zero => simp at hs
  | succ k =>
    let s := ∑ i : Fin k, w i.succ
    have hmass : w 0 + s = 1 := (Fin.sum_univ_succ w).symm.trans hs
    -- If all mass were at zero, testing X would give -1/r = 0.
    have hspos : 0 < s := by
      have hnonneg : 0 ≤ s := sum_nonneg fun i _ => hw i.succ
      refine hnonneg.lt_of_ne fun h => ?_
      have hz : ∀ i : Fin k, w i.succ = 0 := by
        intro i
        exact (sum_eq_zero_iff_of_nonneg (fun j _ => hw (Fin.succ j))).mp h.symm i (mem_univ i)
      have hw0 : w 0 = 1 := by rwa [← h, add_zero] at hmass
      have hx := hm X (natDegree_X.le.trans hd)
      rw [Fin.sum_univ_succ] at hx
      simp [hz, hw0, T, hr.ne'] at hx
    let α : Fin k → ℝ := fun i => s⁻¹ * w i.succ
    apply Implicit.pad (k := k) _ (Nat.le_succ k)
    refine ⟨α, fun i => r⁻¹ * α i, s⁻¹ * (w 0 * r⁻¹), ?_, ?_, ?_⟩
    · exact mul_nonneg (inv_nonneg.mpr hspos.le) (mul_nonneg (hw 0) (inv_nonneg.mpr hr.le))
    · intro i
      exact ⟨mul_nonneg (inv_nonneg.mpr hr.le)
        (mul_nonneg (inv_nonneg.mpr hspos.le) (hw i.succ)),
        (mul_inv_cancel_left₀ hr.ne' (α i)).le⟩
    · intro f hf
      have he := hm f hf
      rw [Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero] at he
      have hsum : s * (∑ i : Fin k, (α i * f.eval (↑(i.val+1) : ℝ) -
          r⁻¹ * α i * (derivative f).eval (↑(i.val+1) : ℝ))) =
          ∑ i : Fin k, w i.succ * (T r f).eval (i.succ.val:ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [T, eval_sub, eval_mul, eval_C, Fin.val_succ]
        unfold α
        rw [mul_sub, ← mul_assoc, mul_inv_cancel_left₀ hspos.ne',
          ← mul_assoc, mul_left_comm s, mul_inv_cancel_left₀ hspos.ne']
        ring
      apply mul_left_cancel₀ hspos.ne'
      rw [hsum, mul_add s, ← mul_assoc s, mul_inv_cancel_left₀ hspos.ne']
      rw [show (T r f).eval 0 = f.eval 0 - r⁻¹ * (derivative f).eval 0 by
        rw [T, eval_sub, eval_mul, eval_C]] at he
      linarith only [he, congrArg (fun z => z * f.eval 0) hmass]

end Threshold

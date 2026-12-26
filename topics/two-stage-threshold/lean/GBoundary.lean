import KBase
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# A boundary for the polynomial tests on the integer grid

In the coordinates y = r x, the operator T r becomes T 1. Minimize the
spacing of the grid among nonzero degree-bounded polynomials whose T 1
is nonnegative on the grid and whose value at zero is nonpositive.
A compactness argument keeps the minimum away from zero. If any such
value were negative at the minimum, a perturbation by a positive constant
would allow a smaller spacing.
-/

noncomputable section
open Polynomial Filter
open scoped Topology

namespace Threshold
namespace Grid

variable {d : ℕ}

private abbrev Coeffs (d : ℕ) := Fin (d+1) → ℝ

private def poly (a : Coeffs d) : ℝ[X] := ∑ m, a m • (X ^ m.val : ℝ[X])

private lemma poly_degree (a : Coeffs d) : (poly a).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [poly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m _
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_smul_le _ _).trans_lt
    (by rw [natDegree_X_pow]; exact lt_of_le_of_lt (Nat.le_of_lt_succ m.isLt) hn))

private lemma poly_coeff (a : Coeffs d) (m : Fin (d+1)) :
    (poly a).coeff m.val = a m := by
  simp [poly, ← C_mul', coeff_X_pow, Fin.val_inj]

private lemma poly_ne_zero {a : Coeffs d} (ha : ∑ m, |a m| = 1) : poly a ≠ 0 := by
  intro he
  have hz (m : Fin (d+1)) : a m = 0 := by rw [← poly_coeff a m, he, coeff_zero]
  simp [hz] at ha

private lemma normalize {q : ℝ[X]} (hq : q.natDegree ≤ d) (hn : q ≠ 0) :
    ∃ (a : Coeffs d) (c : ℝ), (∑ m, |a m|) = 1 ∧ 0 < c ∧ poly a = c • q := by
  let b : Coeffs d := fun m => q.coeff m.val
  have hb : q = poly b := by
    calc
      _ = ∑ i ∈ Finset.range (d + 1), C (q.coeff i) * X ^ i :=
        q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq)
      _ = _ := by rw [← Fin.sum_univ_eq_sum_range]; simp only [poly, b, C_mul']
  let B := ∑ m, |b m|
  have hB : 0 < B :=
    (abs_pos.mpr (leadingCoeff_ne_zero.mpr hn)).trans_le
      (Finset.single_le_sum (f := fun m => |b m|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (⟨q.natDegree, Nat.lt_succ_of_le hq⟩ : Fin (d+1))))
  refine ⟨fun m => B⁻¹ * b m, B⁻¹, ?_, inv_pos.mpr hB, ?_⟩
  · simp only [abs_mul, abs_of_pos (inv_pos.mpr hB), ← Finset.mul_sum]
    exact inv_mul_cancel₀ hB.ne'
  · rw [hb]
    simp only [poly, Finset.smul_sum, smul_smul]

private lemma eval_cont (q : ℝ[X]) : Continuous fun x => q.eval x := by
  simp only [eval_eq_sum]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_pow _)

/-- Joint continuity is needed because the evaluation point and the
polynomial coefficients both vary when we minimize the spacing. -/
private lemma test_cont {α : Type*} [TopologicalSpace α]
    {a : α → Coeffs d} {x : α → ℝ} (ha : Continuous a) (hx : Continuous x) :
    Continuous fun z => (T 1 (poly (a z))).eval (x z) := by
  have hs (z : α) : T 1 (poly (a z)) = ∑ m, a z m • T 1 (X ^ m.val) := by
    simp only [poly, T, map_sum, map_smul, inv_one, map_one, one_mul,
      smul_sub, Finset.sum_sub_distrib]
  simp only [hs, eval_finsetSum, ← C_mul', eval_mul, eval_C]
  exact continuous_finsetSum _ fun m _ =>
    ((continuous_apply m).comp ha).mul ((eval_cont _).comp hx)

private def box (d : ℕ) : Set (ℝ × Coeffs d) :=
  Set.Icc 0 2 ×ˢ Set.Icc (-1) 1

private lemma box_compact (d : ℕ) : IsCompact (box d) :=
  isCompact_Icc.prod isCompact_Icc

/-- Every point x ≥ 0 has a grid point in [x − r, x]. We impose the
weaker condition that some point there passes the polynomial test. This
condition is closed, and at spacing zero it tests x itself. -/
private def nearby (d : ℕ) (x : ℝ) : Set (ℝ × Coeffs d) :=
  Prod.fst '' {z : (ℝ × Coeffs d) × ℝ | z ∈ box d ×ˢ Set.Icc 0 1 ∧
    0 ≤ (T 1 (poly z.1.2)).eval (x - z.2 * z.1.1)}

private lemma nearby_closed (d : ℕ) (x : ℝ) : IsClosed (nearby d x) := by
  unfold nearby
  rw [Set.ofPred_and]
  apply IsCompact.isClosed
  apply IsCompact.image _ continuous_fst
  apply ((box_compact d).prod isCompact_Icc).inter_right
  exact isClosed_le continuous_const
    (test_cont (continuous_snd.comp continuous_fst)
      (continuous_const.sub (continuous_snd.mul (continuous_fst.comp continuous_fst))))

private def constraints (d : ℕ) : Set (ℝ × Coeffs d) :=
  {z | z ∈ box d ∧ (∑ m, |z.2 m|) = 1 ∧ (poly z.2).eval 0 ≤ 0 ∧
    (∀ i : ℕ, 0 ≤ (T 1 (poly z.2)).eval (i * z.1)) ∧
    ∀ x : ℝ, 0 ≤ x → z ∈ nearby d x}

private lemma constraints_compact (d : ℕ) : IsCompact (constraints d) := by
  unfold constraints
  rw [Set.ofPred_and]
  apply (box_compact d).inter_right
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq ?_ continuous_const).inter ((isClosed_le ?_ continuous_const).inter
    ((isClosed_iInter fun i => isClosed_le continuous_const ?_).inter ?_))
  · exact continuous_finsetSum _ fun m _ => ((continuous_apply m).comp continuous_snd).abs
  · simp only [poly, eval_finsetSum, ← C_mul', eval_mul, eval_C]
    exact continuous_finsetSum _ fun m _ =>
      ((continuous_apply m).comp continuous_snd).mul continuous_const
  · exact test_cont continuous_snd (continuous_const.mul continuous_fst)
  · exact isClosed_iInter fun x => isClosed_iInter fun _ => nearby_closed d x

private lemma normalize_constraints {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2)
    {q : ℝ[X]} (hn : q ≠ 0) (hq : q.natDegree ≤ d) (hz : q.eval 0 ≤ 0)
    (hp : ∀ i : ℕ, 0 ≤ (T 1 q).eval (i * r)) :
    ∃ a : Coeffs d, (r, a) ∈ constraints d := by
  obtain ⟨a, c, ha, hc, he⟩ := normalize hq hn
  have hb (m : Fin (d+1)) : |a m| ≤ 1 :=
    (Finset.single_le_sum (f := fun n => |a n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ m)).trans_eq ha
  have hbox : (r, a) ∈ box d := ⟨⟨hr.le, hr2⟩,
    ⟨fun m => (abs_le.mp (hb m)).1, fun m => (abs_le.mp (hb m)).2⟩⟩
  have hgrid (i : ℕ) : 0 ≤ (T 1 (poly a)).eval (i * r) := by
    rw [he, T_smul, ← C_mul', eval_mul, eval_C]
    exact mul_nonneg hc.le (hp i)
  refine ⟨a, hbox, ha, ?_, hgrid, fun x hx => ?_⟩
  · change (poly a).eval 0 ≤ 0
    rw [he, ← C_mul', eval_mul, eval_C]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le hz
  · let u : ℝ := x / r - ⌊x / r⌋₊
    have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Nat.zero_le_self_sub_floor (div_nonneg hx hr.le), (Nat.self_sub_floor_lt_one _).le⟩
    refine ⟨((r, a), u), ⟨⟨hbox, hu⟩, ?_⟩, rfl⟩
    change 0 ≤ (T 1 (poly a)).eval (x - u * r)
    rw [show x - u * r = (⌊x / r⌋₊ : ℝ) * r by
      unfold u; rw [sub_mul, div_mul_cancel₀ _ hr.ne']; ring]
    exact hgrid _

private lemma constraints_nonempty (hd : 2 ≤ d) : (constraints d).Nonempty := by
  have hp (i : ℕ) : 0 ≤ (T 1 (X ^ 2)).eval ((i : ℝ) * 2) := by
    have h : 0 ≤ (i : ℝ) * ((i : ℝ) - 1) := by
      cases i with
      | zero => simp
      | succ i => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
    simp only [T, inv_one, map_one, one_mul, pow_two, derivative_mul, derivative_X, mul_one,
      eval_sub, eval_add, eval_mul, eval_X]
    linarith
  obtain ⟨a, ha⟩ := normalize_constraints (d := d) zero_lt_two le_rfl (pow_ne_zero 2 X_ne_zero)
    (by rw [natDegree_X_pow]; exact hd) (by simp) hp
  exact ⟨(2, a), ha⟩

/-- At spacing zero the extra conditions test the entire half-line. -/
private lemma spacing_pos
    (hhalf : ∀ q : ℝ[X], q ≠ 0 → (∀ x : ℝ, 0 ≤ x → 0 ≤ (T 1 q).eval x) → 0 < q.eval 0)
    {r : ℝ} {a : Coeffs d} (h : (r, a) ∈ constraints d) : 0 < r := by
  obtain ⟨hb, ha, hz, _, hnear⟩ := h
  apply lt_of_le_of_ne hb.1.1
  intro he
  change (0 : ℝ) = r at he
  apply hz.not_gt
  apply hhalf _ (poly_ne_zero ha)
  intro x hx
  obtain ⟨⟨b, u⟩, ⟨_, hp⟩, heq⟩ := hnear x hx
  change b = (r, a) at heq
  subst b
  simpa only [← he, mul_zero, sub_zero] using hp

/-- Strict tests survive a small decrease in spacing. Beyond a fixed
point the leading coefficient controls the sign. For spacings at least
r/2 this leaves only finitely many grid points to check by continuity. -/
private lemma smaller_spacing {r : ℝ} (hr : 0 < r) {p : ℝ[X]}
    (h : ∀ i : ℕ, 0 < p.eval (i * r)) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ ∀ i : ℕ, 0 ≤ p.eval (i * t) := by
  have hn : p ≠ 0 := by
    intro he
    simpa [he] using h 0
  have hl : 0 < p.leadingCoeff := by
    apply lt_of_le_of_ne _ (leadingCoeff_ne_zero.mpr hn).symm
    apply ge_of_tendsto (p.tendsTo_atTop_div_nhds_leadingCoeff.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hr))
    exact Eventually.of_forall fun i =>
      div_nonneg (h i).le (pow_nonneg (mul_nonneg (Nat.cast_nonneg i) hr.le) _)
  have hp : ∀ᶠ x : ℝ in atTop, 0 ≤ p.eval x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      p.tendsTo_atTop_div_nhds_leadingCoeff.eventually (lt_mem_nhds hl)] with x hx hpx
    exact ((div_pos_iff.mp hpx).resolve_right (fun hd =>
      (pow_nonneg hx _).not_gt hd.2)).1.le
  obtain ⟨A, hA⟩ := eventually_atTop.mp hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hr)).eventually_ge_atTop A)
  have hfinite : ∀ᶠ t : ℝ in 𝓝 r, ∀ i ∈ Set.Iic N, 0 < p.eval (i * t) := by
    rw [eventually_all_finite (Set.finite_Iic N)]
    intro i _
    have hc : Continuous fun t : ℝ => p.eval (i * t) :=
      (eval_cont p).comp (continuous_const.mul continuous_id)
    exact hc.continuousAt.eventually (lt_mem_nhds (h i))
  obtain ⟨l, u, ⟨hlr, hru⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hfinite
  obtain ⟨t, hlt, htr⟩ := exists_between (max_lt hlr (half_lt_self hr))
  obtain ⟨hlt, hrt⟩ := max_lt_iff.mp hlt
  refine ⟨t, (half_pos hr).trans hrt, htr, fun i => ?_⟩
  rcases le_total i N with hi | hi
  · exact (hsub ⟨hlt, htr.trans hru⟩ i hi).le
  exact hA _ ((hN i hi).trans (mul_le_mul_of_nonneg_left hrt.le (Nat.cast_nonneg i)))

private theorem scaled_boundary (hd : 2 ≤ d)
    (hhalf : ∀ q : ℝ[X], q ≠ 0 → (∀ x : ℝ, 0 ≤ x → 0 ≤ (T 1 q).eval x) → 0 < q.eval 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ q : ℝ[X], q.natDegree ≤ d → (∀ i : ℕ, 0 ≤ (T 1 q).eval (i * r)) → 0 ≤ q.eval 0) ∧
      ∃ q : ℝ[X], q ≠ 0 ∧ q.natDegree ≤ d ∧
        (∀ i : ℕ, 0 ≤ (T 1 q).eval (i * r)) ∧ q.eval 0 = 0 := by
  obtain ⟨⟨r, a⟩, ha, hmin⟩ := (constraints_compact d).exists_isMinOn
    (constraints_nonempty hd) continuous_fst.continuousOn
  have hr := spacing_pos hhalf ha
  have hr2 : r ≤ 2 := ha.1.1.2
  have hbound (q : ℝ[X]) (hq : q.natDegree ≤ d) (hp : ∀ i : ℕ, 0 ≤ (T 1 q).eval (i * r)) :
      0 ≤ q.eval 0 := by
    by_contra! hneg
    obtain ⟨ε, hε, hεq⟩ := exists_between (neg_pos.mpr hneg)
    let f := q + C ε
    have hf : f.natDegree ≤ d := by
      rw [show f = q + C ε from rfl, natDegree_add_C]
      exact hq
    have hz : f.eval 0 < 0 := by
      rw [show f = q + C ε from rfl, eval_add, eval_C]
      linarith
    have hn : f ≠ 0 := by intro he; simp [he] at hz
    have hpos (i : ℕ) : 0 < (T 1 f).eval (i * r) := by
      have he : T 1 (C ε) = C ε := by simp [T]
      rw [show f = q + C ε from rfl, T_add, he, eval_add, eval_C]
      exact add_pos_of_nonneg_of_pos (hp i) hε
    obtain ⟨t, ht, htr, hgrid⟩ := smaller_spacing hr hpos
    obtain ⟨b, hb⟩ := normalize_constraints ht (htr.le.trans hr2) hn hf hz.le hgrid
    exact htr.not_ge (hmin hb)
  obtain ⟨_, hnorm, hz, hp, _⟩ := ha
  exact ⟨r, hr, hbound, poly a, poly_ne_zero hnorm, poly_degree a, hp,
    le_antisymm hz (hbound _ (poly_degree a) hp)⟩

private lemma rescale {r : ℝ} (hr : 0 < r) (q : ℝ[X]) :
    (q.comp (C r * X)).natDegree = q.natDegree ∧
    (q.comp (C r * X)).eval 0 = q.eval 0 ∧
    ∀ x : ℝ, (T r (q.comp (C r * X))).eval x = (T 1 q).eval (x * r) := by
  refine ⟨by rw [natDegree_comp, natDegree_C_mul_X r hr.ne', mul_one], by simp, fun x => ?_⟩
  simp only [T, derivative_comp, derivative_mul, derivative_C, derivative_X, zero_mul,
    zero_add, mul_one, eval_sub, eval_comp, eval_mul, eval_C, eval_X, inv_one, one_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, mul_comm r x]

private lemma undo {r : ℝ} (hr : 0 < r) (q : ℝ[X]) :
    (q.comp (C r * X)).comp (C r⁻¹ * X) = q := by
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hr.ne', map_one, one_mul, comp_X]

end Grid

/-- A positive radius at which the grid tests imply nonnegativity at
zero for all polynomials through degree d, with equality for a nonzero
polynomial in this space. The premise concerns only the half-line. -/
theorem grid_boundary {d : ℕ} (hd : 2 ≤ d)
    (hhalf : ∀ q : ℝ[X], q ≠ 0 → (∀ x : ℝ, 0 ≤ x → 0 ≤ (T 1 q).eval x) → 0 < q.eval 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ q : ℝ[X], q.natDegree ≤ d → (∀ i : ℕ, 0 ≤ (T r q).eval (i : ℝ)) → 0 ≤ q.eval 0) ∧
      ∃ q : ℝ[X], q ≠ 0 ∧ q.natDegree ≤ d ∧
        (∀ i : ℕ, 0 ≤ (T r q).eval (i : ℝ)) ∧ q.eval 0 = 0 := by
  obtain ⟨r, hr, hbound, q, hn, hq, hp, hz⟩ := Grid.scaled_boundary hd hhalf
  obtain ⟨hdq, hzq, htq⟩ := Grid.rescale hr q
  refine ⟨r, hr, ?_, q.comp (C r * X), ?_, hdq.le.trans hq, ?_, hzq.trans hz⟩
  · intro f hf h
    let p := f.comp (C r⁻¹ * X)
    have he : p.comp (C r * X) = f := by
      simpa only [inv_inv, p] using Grid.undo (inv_pos.mpr hr) f
    obtain ⟨hdp, hzp, htp⟩ := Grid.rescale hr p
    rw [he] at hdp hzp htp
    rw [hzp]
    exact hbound p (hdp.ge.trans hf) fun i => (h i).trans_eq (htp i)
  · intro he
    apply hn
    rw [← Grid.undo hr q, he, zero_comp]
  · intro i
    rw [htq]
    exact hp i

end Threshold

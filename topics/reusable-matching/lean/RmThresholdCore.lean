import RmCapture

/-!
Resample the rank of one resource. At each other resource, a positive charge is
possible only beyond a fixed threshold. The same maximizing rank simultaneously
bounds all the charged assignments, because earlier assignments are stable.
-/

noncomputable section
namespace Reuse
open scoped Classical
variable {R V T : Type} [Fintype R] [Fintype V] [LinearOrder V] [Fintype T]

/-- A column with fixed gap `w`, common scale `k` and assignment `y`.
A positive charge implies a genuine positive scale even when rewards may vanish. -/
private theorem column_bound (D : RankKit R) (a b k w y : ℝ) (f : R → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hy : 0 ≤ y)
    (tail : ∀ x : ℝ, a < x → x * (∑ i, if x ≤ D.g i then D.p i else 0) ≤ b)
    (pos : ∀ i, 0 < f i → a * k < w ∧ w ≤ k * D.g i ∧ f i ≤ w * y) :
    ∑ i, D.p i * f i ≤ k * b * y := by
  by_cases charge : ∃ i, 0 < f i
  · obtain ⟨j, hj⟩ := charge
    obtain ⟨hgap, hupper, _⟩ := pos j hj
    have hw : 0 ≤ w := (mul_nonneg ha hk).trans hgap.le
    have hk' : 0 < k := by
      rcases hk.eq_or_lt with h | h
      · rw [← h, mul_zero] at hgap
        rw [← h, zero_mul] at hupper
        exact (hgap.not_ge hupper).elim
      · exact h
    let x := w / k
    have hx : a < x := (lt_div_iff₀ hk').mpr hgap
    calc
      ∑ i, D.p i * f i ≤ ∑ i, (if x ≤ D.g i then D.p i else 0) * (w * y) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : 0 < f i
        · obtain ⟨_, hu, hc⟩ := pos i h
          have hi : x ≤ D.g i := (div_le_iff₀' hk').mpr hu
          rw [ite_eq_left hi]
          exact mul_le_mul_of_nonneg_left hc (D.pnonneg i)
        · have hz := mul_nonpos_of_nonneg_of_nonpos (D.pnonneg i) (le_of_not_gt h)
          refine hz.trans (mul_nonneg ?_ (mul_nonneg hw hy))
          split
          · exact D.pnonneg i
          · exact le_rfl
      _ = k * (x * ∑ i, if x ≤ D.g i then D.p i else 0) * y := by
        rw [← Finset.sum_mul, ← mul_assoc k x, show k * x = w from mul_div_cancel₀ w hk'.ne']
        ring
      _ ≤ k * b * y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tail x hx) hk) hy
  · have hz : ∀ i, f i ≤ 0 := fun i => le_of_not_gt fun hi => charge ⟨i, hi⟩
    exact le_trans (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (D.pnonneg i) (hz i)) (mul_nonneg (mul_nonneg hk hb) hy)

namespace Profile
variable {D : RankKit R} {c : V → ℝ} {z : V → T → ℝ} {A : (V → R) → V → T → ℝ}
    (H : Profile D c z A)

include H

/-- Lowering the priority of `u` keeps every earlier resource earlier,
including when the two prices tie. -/
private theorem keep_before (r : V → R) (u v : V) (i j : R)
    (h : D.before c (Function.update r u i) v u) (hij : D.g i ≤ D.g j) :
    D.before c (Function.update r u j) v u := by
  have hv : v ≠ u := by
    rintro rfl
    exact D.irref _ _ _ h
  have eq : D.price c (Function.update r u j) v = D.price c (Function.update r u i) v := by
    simp only [RankKit.price, Function.update_of_ne hv]
  have hu : D.price c (Function.update r u j) u ≤ D.price c (Function.update r u i) u := by
    simp only [RankKit.price, Function.update_self]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hij D.eps_pos.le) _) (H.cn u)
  unfold RankKit.before at *
  rw [eq]
  rcases h with h | ⟨he, hvu⟩
  · exact Or.inl (hu.trans_lt h)
  · rw [he]
    exact hu.lt_or_eq.imp_right fun h' => ⟨h'.symm, hvu⟩

/-- A positive local cost must be charged to an earlier assignment, with a gap
determined by its own rank. The tail bound is paid once over all assignments. -/
theorem threshold_bound (u : V) (t : T) (a b : ℝ) (w : V → R → ℝ) (f : (V → R) → V → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (tail : ∀ x : ℝ, a < x → x * (∑ i, if x ≤ D.g i then D.p i else 0) ≤ b)
    (pos : ∀ r v, 0 < f r v →
      D.before c r v u ∧ a * (D.eps * c u) < w v (r v) ∧
      w v (r v) ≤ D.eps * c u * D.g (r u) ∧ f r v ≤ w v (r v) * A r v t) :
    D.av (fun r => ∑ v, f r v) ≤ D.eps * c u * b := by
  have hk : 0 ≤ D.eps * c u := mul_nonneg D.eps_pos.le (H.cn u)
  rw [D.av_resample u, ← D.av_const (V := V) (D.eps * c u * b)]
  refine D.av_mono fun r => ?_
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image D.g ⟨r u, Finset.mem_univ _⟩
  let s := fun i => Function.update r u i
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ v, D.eps * c u * b * A (s j) v t := by
      refine Finset.sum_le_sum fun v _ => ?_
      refine column_bound D a b _ (w v (r v)) _ (fun i => f (s i) v)
        ha hb hk (H.an (s j) v t) tail ?_
      intro i hi
      obtain ⟨he, hgap, hupper, hcost⟩ := pos (s i) v hi
      have hv : v ≠ u := by
        rintro rfl
        exact D.irref _ _ _ he
      have hlate : D.before c (s j) v u := H.keep_before r u v i j he (hj i (Finset.mem_univ _))
      have eq : A (s i) v t = A (s j) v t := by
        refine H.stable u _ _ v t ?_ he hlate
        intro y hy
        simp only [s, Function.update_of_ne hy]
      have hv' : s i v = r v := Function.update_of_ne hv _ _
      have hu' : s i u = i := Function.update_self _ _ _
      rw [hv'] at hgap
      rw [hv', hu'] at hupper
      rw [hv', eq] at hcost
      exact ⟨hgap, hupper, hcost⟩
    _ ≤ D.eps * c u * b := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg hk hb) (H.asum (s j) t)

end Profile
end Reuse

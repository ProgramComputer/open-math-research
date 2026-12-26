import GComparison

/-!
# Attainment and quadrature at a fixed history

A strict separator stays positive on the finitely many cells in a fixed
history. Thus a positive supremum is attainable. At the sharp two-stage
radius, the two strict tests force all weights on stages zero and one
to vanish. The remaining weights give a positive quadrature rule on
the prescribed lags.
-/

noncomputable section
namespace Threshold
open Polynomial Finset Filter
open scoped Topology

/-- Every positive fixed-history supremum is attained in the moment formulation.
The order and number of stages are unrestricted. -/
theorem feasible_fixed {s k p : ℕ} {r : ℝ} (hr : 0 < r) (he : polyR s k p = r) :
    Feasible s k p r := by
  let A := insert 0 {t : ℝ | 0 < t ∧ PolyFeasible s k p t}
  have hb : BddAbove A := by
    by_contra h
    exact hr.ne' (he.symm.trans (Real.sSup_of_not_bddAbove h))
  have hc : r ∈ closure A := by
    rw [← he]
    exact csSup_mem_closure (Set.insert_nonempty _ _) hb
  have near : ∃ᶠ t in 𝓝 r, Feasible s k p t := by
    apply ((mem_closure_iff_frequently.mp hc).and_eventually (lt_mem_nhds hr)).mono
    rintro t ⟨ht,ht0⟩
    rcases Set.mem_insert_iff.mp ht with hz | ⟨_,hf⟩
    · exact (ht0.ne' hz).elim
    · exact (lp_iff_feasible ht0).mp ((polyFeasible_iff_lp ht0).mp hf)
  have hk : 1 ≤ k := by
    obtain ⟨_,_,_,hs,_⟩ := near.exists
    by_contra h
    have hz : k = 0 := by omega
    subst k
    simp at hs
  by_contra h
  obtain ⟨q,hd,hz,hq⟩ := strict_separator hk h
  have hpos : ∀ᶠ t in 𝓝 r, ∀ a : Fin k × Fin (s+1),
      0 < cell t (a.1.val+1) a.2.val q := by
    apply eventually_all.mpr
    intro a
    apply (cell_lim hr tendsto_id _ _ q).eventually_const_lt
    exact hq _ (Nat.succ_pos _) a.1.isLt _ (Nat.le_of_lt_succ a.2.isLt)
  obtain ⟨t,⟨v,hv,hs,hm⟩,ht⟩ := (near.and_eventually hpos).exists
  have hzero := (hm q hd).trans hz
  rw [sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg (hv a) (ht a).le)] at hzero
  have hv0 : ∑ a, v a = 0 := sum_eq_zero fun a ha =>
    (mul_eq_zero.mp (hzero a ha)).resolve_right (ht a).ne'
  exact zero_ne_one (hv0.symm.trans hs)

/-- Translate the contact factor by a positive lag. Its degree is too small
for contact, so its first moment is strictly positive. Its double moment is
strictly positive by the sum-of-nodes test. -/
private lemma lag_test {r : ℝ} {k p : ℕ} {w : Fin k → ℝ} {H : ℝ[X]}
    (g : SharpGrid r (p+1) k w H) (he : Even (p+1)) {i : ℕ} (hi : 0 < i) :
    0 < (U r (U r H)).eval (i:ℝ) ∧
    0 < (U r H).eval (i:ℝ) ∧ 0 ≤ H.eval (i:ℝ) := by
  have hn : H ≠ 0 := fun h => g.contact.1 (by rw [h,mul_zero])
  have hd := g.degree
  rw [natDegree_X_mul hn] at hd
  have hg (j : ℕ) (hj : 0 < j) : 0 ≤ H.eval (j:ℝ) := by
    have h := g.contact.2.1 j
    rw [eval_mul,eval_X] at h
    exact nonneg_of_mul_nonneg_right h (Nat.cast_pos.mpr hj)
  let F := H.comp (X + C (i:ℝ))
  have hn' : F ≠ 0 := comp_X_add_C_ne_zero_iff.mpr hn
  have hf : F.natDegree < p+1 := (shift_degree _ H).trans_lt (by omega)
  have hg' : Grid F := by
    intro j
    simpa [F,eval_comp] using hg (j+i) (by omega)
  have h₁ : 0 < moment0 r F := by
    apply (g.admissible F hf.le hg').lt_of_ne
    exact fun hz => hf.not_ge (g.minimal F ⟨hn',hg',hz.symm⟩)
  have h₂ := double_pos g.positive he w g.rule.1 g.rule.2.1 g.rule.2.2 hn' hf.le hg'
  rw [moment_translate] at h₁
  simp only [F,U_translate,eval_comp,eval_add,eval_C,eval_X,zero_add] at h₂
  exact ⟨h₂,h₁,hg i hi⟩

/-- At the sharp radius, every feasible two-stage history makes the double
moment nonnegative on polynomials nonnegative at its own lags. -/
theorem SharpGrid.two_rule {r : ℝ} {k p l : ℕ} {w : Fin k → ℝ} {H : ℝ[X]}
    (g : SharpGrid r (p+1) k w H) (he : Even (p+1)) (h : Feasible 2 l p r)
    (q : ℝ[X]) (hd : q.natDegree ≤ p)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ l → 0 ≤ q.eval (i:ℝ)) :
    0 ≤ (U r (U r q)).eval 0 := by
  have hn : H ≠ 0 := fun h => g.contact.1 (by rw [h,mul_zero])
  have hdeg := g.degree
  rw [natDegree_X_mul hn] at hdeg
  have hz : (U r (U r H)).eval 0 = 0 := by
    have hc := g.contact.2.2
    rw [moment_X_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_left (inv_pos.mpr g.positive).ne'
  let f (a : Fin l × Fin (2+1)) := cell r (a.1.val+1) a.2.val (U r (U r H))
  have htest (a : Fin l × Fin (2+1)) : 0 ≤ f a ∧ (f a = 0 → a.2.val = 2) := by
    obtain ⟨h₀,h₁,h₂⟩ := lag_test g he (Nat.succ_pos a.1.val)
    unfold f
    rcases (show a.2.val = 0 ∨ a.2.val = 1 ∨ a.2.val = 2 by omega) with e | e | e
    · rw [e]
      exact ⟨h₀.le,fun hz => (h₀.ne' hz).elim⟩
    · rw [e]
      have ht : 0 < cell r (a.1.val+1) 1 (U r (U r H)) := by
        change 0 < (T r (U r (U r H))).eval _
        rw [T_U]
        exact h₁
      exact ⟨ht.le,fun hz => (ht.ne' hz).elim⟩
    · rw [e]
      refine ⟨?_,fun _ => rfl⟩
      change 0 ≤ (T r (T r (U r (U r H)))).eval _
      rw [T_U,T_U]
      exact h₂
  obtain ⟨v,hv,_,hm⟩ := h
  have hzero : ∑ a, v a * f a = 0 :=
    (hm (U r (U r H)) (by rw [U_deg,U_deg]; omega)).trans hz
  rw [sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg (hv a) (htest a).1)] at hzero
  rw [← hm (U r (U r q)) (by rwa [U_deg,U_deg])]
  refine sum_nonneg fun a ha => ?_
  rcases mul_eq_zero.mp (hzero a ha) with hv0 | hf
  · rw [hv0,zero_mul]
  apply mul_nonneg (hv a)
  rw [(htest a).2 hf]
  change 0 ≤ (T r (T r (U r (U r q)))).eval _
  rw [T_U,T_U]
  exact hp _ (Nat.succ_pos _) a.1.isLt

#print axioms feasible_fixed
#print axioms SharpGrid.two_rule
end Threshold

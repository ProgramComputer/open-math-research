import GImplicit
import GExplicit
import KTransfer

/-!
# Global two-stage thresholds and implicit coefficients

Use the same quadrature for both global optima. If two consecutive
even implicit orders had equal optimum, the lower-order contact would
contradict minimality at the higher order.
-/

noncomputable section
namespace Threshold
open Polynomial

private lemma SharpGrid.implicit_bound {r t : ℝ} {k l d : ℕ}
    {w : Fin k → ℝ} {H : ℝ[X]} (g : SharpGrid r d k w H) (h : Implicit l d t) :
    t ≤ r := by
  have hd := g.degree
  have h0 : (U r (X * H)).eval 0 = 0 := g.contact.2.2
  have h1 : (derivative (U r (X * H))).eval 0 = 0 := by
    have hz : (T r (U r (X * H))).eval 0 = 0 := by simp
    rw [T,eval_sub,eval_mul,eval_C,h0,zero_sub,neg_eq_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_pos.mpr g.positive).ne'
  exact implicit_upper g.positive (U_ne r g.contact.1)
    ((U_deg _ _).le.trans hd.le) h0 h1 (by rw [T_U]; exact g.contact.2.1)
    (g.admissible.shift hd.le g.contact.2.1) h

private theorem optimum {P : ℝ → Prop} {r : ℝ} (hr : 0 < r)
    (hb : ∀ t : ℝ, 0 < t → P t → t ≤ r) :
    sSup (insert 0 {t : ℝ | 0 < t ∧ P t}) ≤ r ∧
    (P r → sSup (insert 0 {t : ℝ | 0 < t ∧ P t}) = r) := by
  have hu : r ∈ upperBounds (insert 0 {t : ℝ | 0 < t ∧ P t}) := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨ht,hpt⟩
    · exact hr.le
    · exact hb t ht hpt
  refine ⟨csSup_le (Set.insert_nonempty _ _) fun _ h => hu h,fun h => ?_⟩
  exact IsGreatest.csSup_eq ⟨Set.mem_insert_iff.mpr (.inr ⟨hr,h⟩),hu⟩

private lemma SharpGrid.implicit_value {r : ℝ} {k d : ℕ}
    {w : Fin k → ℝ} {H : ℝ[X]} (g : SharpGrid r d k w H) (hd : 1 ≤ d) (l : ℕ) :
    implicitC l d ≤ r ∧ (k ≤ l → Implicit l d r ∧ implicitC l d = r) := by
  have ho := optimum (P := Implicit l d) g.positive (fun _ _ h => g.implicit_bound h)
  refine ⟨ho.1,fun hkl => ?_⟩
  have hf := (implicit_lower g.positive hd w g.rule.1 g.rule.2.1 g.rule.2.2).pad hkl
  exact ⟨hf,ho.2 hf⟩

private lemma SharpGrid.explicit_value {r : ℝ} {k p : ℕ}
    {w : Fin k → ℝ} {H : ℝ[X]} (g : SharpGrid r (p+1) k w H)
    (he : Even (p+1)) (l : ℕ) :
    polyR 2 l p ≤ r ∧ (k ≤ l → PolyFeasible 2 l p r ∧ polyR 2 l p = r) := by
  have heq (t : ℝ) (ht : 0 < t) : PolyFeasible 2 l p t ↔ Feasible 2 l p t :=
    (polyFeasible_iff_lp ht).trans (lp_iff_feasible ht)
  have ho := optimum (P := PolyFeasible 2 l p) g.positive
    (fun t ht h => g.explicit_upper he ((heq t ht).mp h))
  refine ⟨ho.1,fun hkl => ?_⟩
  have hf := (heq r g.positive).mpr ((g.rule.explicit_lower g.positive).pad hkl)
  exact ⟨hf,ho.2 hf⟩


/-- The proposed correction holds in all odd orders. The index printed
in Conjecture 4.5.2 yields a strict inequality at every odd order ≥ 3. -/
theorem two_stage_comparison : TwoStageComparison := by
  intro n
  have he : Even (2*n+2) := by rw [Nat.even_iff]; omega
  obtain ⟨r,k,w,H,g⟩ := sharp_grid (by omega) he
  have him := g.implicit_value (by omega)
  have hex := g.explicit_value he
  refine ⟨r,g.positive,fun l _ => ⟨(hex l).1,(him l).1⟩,⟨k+1,by omega,?_⟩,?_⟩
  · intro l hl
    obtain ⟨hp,hp'⟩ := (hex l).2 (by omega)
    obtain ⟨hi,hi'⟩ := (him l).2 (by omega)
    exact ⟨hp,hi,hp',hi'⟩
  · intro hn
    have hlow : Even (2*n) := by rw [Nat.even_iff]; omega
    obtain ⟨s,j,v,F,f⟩ := sharp_grid (by omega) hlow
    have hle : r ≤ s := by
      have hu := ((him k).2 le_rfl).1
      exact f.implicit_bound (hu.lower_order (by omega))
    have hne : r ≠ s := by
      rintro rfl
      have hmin := g.minimal _ f.contact
      have hf := f.degree
      omega
    have hs := ((f.implicit_value (by omega) (j+1)).2 (by omega)).2
    exact ⟨j+1,by omega,(hle.lt_of_ne hne).trans_eq hs.symm⟩

#print axioms two_stage_comparison
end Threshold

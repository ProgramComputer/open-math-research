import RowOrthogonal
import RowInterval

/-!
Orthogonality gives the sign test of RowOrthogonal. The two constant
multipliers force opposite signs. Select the least interior root,
divide it out, and repeat on the smaller degree. A repeated root
would already contradict the sign test at the current stage.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {f : RowFn} {μ : ℕ → ℝ} {r : ℝ} {x : ℕ → ℝ}

theorem RowSignTest.has_zero (ht : RowSignTest (n+1) f) (hf : RowDegree (n+1) f) :
    ∃ r, |r| < 1 ∧ rowVal f r = 0 := by
  have test (a : ℝ) (ha : a ≠ 0) : ∃ s, |s| ≤ 1 ∧ rowVal f s * a < 0 := by
    have ne : (fun w : ℕ → ℝ => a * w 0) ≠ 0 := by
      intro z
      exact ha (by simpa using congrFun z (fun _ => 1))
    obtain ⟨s,hs,h⟩ := ht 0 (by omega) _ (RowDegree.constant a) ne
    exact ⟨s,hs,by simpa only [rowVal,pow_zero,mul_one] using h⟩
  obtain ⟨a,ha,fa⟩ := test 1 one_ne_zero
  obtain ⟨b,hb,fb⟩ := test (-1) (by norm_num)
  exact hf.opposite ha hb (by simpa using fa) (by simpa using fb)

/-- After division by the first linear factor, the old derivative at
any later zero is the new derivative times the nonzero factor. -/
theorem RowRoots.prepend (h : RowRoots n (rowDiv r f) x) (hf : RowDegree (n+1) f)
    (hr : |r| < 1) (z : rowVal f r = 0)
    (least : ∀ s, |s| < 1 → rowVal f s = 0 → r ≤ s)
    (ne : rowVal (rowDiv r f) r ≠ 0) :
    ∃ y, RowRoots (n+1) f y := by
  let y : ℕ → ℝ
    | 0 => r
    | i+1 => x i
  have eq (s : ℝ) : (s-r) * rowVal (rowDiv r f) s = rowVal f s := by
    rw [hf.row.evalDiv,z,sub_zero]
  have root (i : ℕ) (hi : i < n) : rowVal f (x i) = 0 := by
    rw [← eq,h.zeros i hi,mul_zero]
  have before (i : ℕ) (hi : i < n) : r < x i := by
    apply (least _ (h.inside i hi) (root i hi)).lt_of_ne
    exact fun e => ne (e.symm ▸ h.zeros i hi)
  refine ⟨y,?_,?_,?_,?_,?_⟩
  · intro i hi j hj lt
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact before j (by omega)
      | succ i => exact h.increasing i (by omega) j (by omega) (by omega)
  · rintro (_|i) hi
    · exact hr
    · exact h.inside i (by omega)
  · rintro (_|i) hi
    · exact z
    · exact root i (by omega)
  · rintro (_|i) hi
    · rwa [show y 0 = r from rfl,← rowDiv_self]
    · have lt : i < n := by omega
      have d := (hf.div r).row.derivLinear r (x i)
      rw [hf.row.factor z,h.zeros i lt,zero_add] at d
      exact d.symm ▸ mul_ne_zero (sub_ne_zero.mpr (before i lt).ne') (h.simple i lt)
  · intro s hs
    rw [← eq,mul_eq_zero,sub_eq_zero] at hs
    rcases hs with e|e
    · exact ⟨0,by omega,e.symm⟩
    obtain ⟨i,hi,v⟩ := h.complete s e
    exact ⟨i+1,by omega,v⟩

theorem RowSignTest.roots (ht : RowSignTest n f) (hf : RowDegree n f) (hne : f ≠ 0) :
    ∃ x, RowRoots n f x := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => 0,?_,?_,?_,?_,fun r hr => (hf.no_zero hne r hr).elim⟩ <;>
      intro i hi <;> omega
  | succ n ih =>
    obtain ⟨r,hr,z,least⟩ := hf.least_zero hne (ht.has_zero hf)
    obtain ⟨_,h⟩ := ih (ht.div hf.row z) (hf.div r) (hf.row.div_ne_zero hne z)
    exact h.prepend hf hr z least (ht.simple hf hne z)

theorem RowDegree.orthogonal_roots (hf : RowDegree n f) (hne : f ≠ 0)
    (hpos : RowPositive (2*n-1) μ) (horth : ∀ i < n, f (fun j => μ (j+i)) = 0) :
    ∃ x : ℕ → ℝ, RowRoots n f x :=
  (hf.sign_test hne hpos horth).roots hf hne

theorem via_orthogonality : OrthogonalRootTest :=
  fun _ _ _ hf => hf.orthogonal_roots

end CellAverage

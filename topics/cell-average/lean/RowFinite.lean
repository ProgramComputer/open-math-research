import RowPoly

/-! Factoring off one linear factor reduces the degree and makes the
real zero set finite. This permits selection of the least interior zero
and gives a direct proof that products of nonzero rows are nonzero. -/
noncomputable section
namespace CellAverage
open Finset

variable {n k : ℕ} {f g : RowFn} {r : ℝ}

theorem Row.div_ne_zero (hf : Row f) (hne : f ≠ 0) (hr : rowVal f r = 0) :
    rowDiv r f ≠ 0 := by
  intro z
  apply hne
  rw [← hf.factor hr,z]
  rfl

theorem rowLinear_ne_zero (h : f ≠ 0) (r : ℝ) : rowLinear r f ≠ 0 := by
  intro z
  apply h
  rw [← rowDiv_linear r f,z]
  rfl

theorem RowDegree.no_zero (hf : RowDegree 0 f) (hne : f ≠ 0) (r : ℝ) :
    rowVal f r ≠ 0 := by
  intro hr
  apply hf.row.div_ne_zero hne hr
  funext w
  apply hf.rowX.vanish (fun i _ => difference r w i)
  intro i j d
  rw [show i = 0 by omega,difference]

theorem RowDegree.real_zeros (hf : RowDegree n f) (hne : f ≠ 0) :
    ∃ S : Finset ℝ, ∀ x : ℝ, x ∈ S ↔ rowVal f x = 0 := by
  induction n generalizing f with
  | zero => exact ⟨∅,fun x => by simp [hf.no_zero hne x]⟩
  | succ n ih =>
    by_cases h : ∃ r, rowVal f r = 0
    · obtain ⟨r,hr⟩ := h
      obtain ⟨S,hS⟩ := ih (hf.div r) (hf.row.div_ne_zero hne hr)
      refine ⟨insert r S,fun x => ?_⟩
      have eq := hf.row.evalDiv r x
      rw [hr,sub_zero] at eq
      rw [mem_insert,hS,← eq,mul_eq_zero,sub_eq_zero]
    · exact ⟨∅,fun x => by simp [show rowVal f x ≠ 0 from fun z => h ⟨x,z⟩]⟩

theorem RowDegree.least_zero (hf : RowDegree n f) (hne : f ≠ 0)
    (h : ∃ r, |r| < 1 ∧ rowVal f r = 0) :
    ∃ r, |r| < 1 ∧ rowVal f r = 0 ∧ ∀ x, |x| < 1 → rowVal f x = 0 → r ≤ x := by
  obtain ⟨S,hS⟩ := hf.real_zeros hne
  let T := S.filter (fun x => |x| < 1)
  have mem (x : ℝ) : x ∈ T ↔ rowVal f x = 0 ∧ |x| < 1 := by
    simp only [T,mem_filter,hS]
  obtain ⟨x,hx,z⟩ := h
  have ne : T.Nonempty := ⟨x,(mem x).mpr ⟨z,hx⟩⟩
  have r := (mem _).mp (T.min'_mem ne)
  exact ⟨_,r.2,r.1,fun y hy zy => T.min'_le _ ((mem y).mpr ⟨zy,hy⟩)⟩

theorem RowDegree.mul_ne_zero (hf : RowDegree n f) (hg : RowDegree k g)
    (nf : f ≠ 0) (ng : g ≠ 0) : rowMul f g ≠ 0 := by
  obtain ⟨S,hS⟩ := hf.real_zeros nf
  obtain ⟨T,hT⟩ := hg.real_zeros ng
  let U := insert (0:ℝ) (S ∪ T)
  have hU : U.Nonempty := ⟨0,mem_insert_self _ _⟩
  let x := U.max' hU + 1
  have hx : x ∉ S ∪ T :=
    fun h => (lt_add_of_pos_right (U.max' hU) zero_lt_one).not_ge
      (U.le_max' _ (mem_insert_of_mem h))
  rw [mem_union,hS,hT,← mul_eq_zero,← hf.evalMul hg] at hx
  exact fun z => hx (by rw [z]; rfl)

end CellAverage

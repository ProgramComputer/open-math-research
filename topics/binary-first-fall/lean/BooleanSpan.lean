import BinaryDegree
import Mathlib.LinearAlgebra.Span.Basic

open scoped BigOperators

namespace Semaev

variable {ι K : Type*} [Fintype ι] [Field K]

private def coordinate (i : ι) (x : ι → ZMod 2) : K :=
  if x i = 0 then 0 else 1

/-- The Boolean monomial indexed by its set of occurring variables. -/
def squarefreeMonomial (s : Finset ι) : (ι → ZMod 2) → K :=
  ∏ i ∈ s, coordinate i

/-- The coefficient span of squarefree monomials of total degree at most d. -/
def squarefreeSpan (d : ℕ) : Submodule K ((ι → ZMod 2) → K) :=
  Submodule.span K {f | ∃ s : Finset ι, s.card ≤ d ∧ f = squarefreeMonomial s}

omit [Fintype ι] in
private theorem coordinate_mul_self (i : ι) :
    coordinate (K := K) i * coordinate i = coordinate i := by
  funext x
  change (if x i = 0 then 0 else 1) * (if x i = 0 then 0 else 1) =
    (if x i = 0 then 0 else 1 : K)
  split <;> simp

omit [Fintype ι] in
private theorem coordinate_mul_monomial [DecidableEq ι] (i : ι) (s : Finset ι) :
    coordinate (K := K) i * squarefreeMonomial s = squarefreeMonomial (insert i s) := by
  unfold squarefreeMonomial
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi]
    have h := Finset.mul_prod_erase s (coordinate (K := K)) hi
    calc
      coordinate i * ∏ j ∈ s, coordinate j =
          coordinate i * (coordinate i * ∏ j ∈ s.erase i, coordinate j) := by rw [h]
      _ = coordinate i * ∏ j ∈ s.erase i, coordinate j := by
        rw [← mul_assoc, coordinate_mul_self]
      _ = _ := h
  · rw [Finset.prod_insert hi]

private theorem lin_as_sum (u : ι → K) :
    lin u = ∑ i, u i • coordinate i := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordinate, lin]

private theorem leDeg_squarefreeMonomial (s : Finset ι) :
    LeDeg s.card (squarefreeMonomial (K := K) s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [squarefreeMonomial, Finset.prod_empty, Finset.card_empty]
    exact LeDeg.const 0 1
  | @insert i s hi ih =>
    rw [← coordinate_mul_monomial, Finset.card_insert_of_notMem hi]
    have hcoord : coordinate (K := K) i = lin (Pi.single i 1) := by
      funext x
      exact (lin_coordinate i x).symm
    rw [hcoord]
    exact ih.lin_mul (Pi.single i 1)

omit [Fintype ι] in
private theorem coordinate_mul_mem_squarefreeSpan {d : ℕ} (i : ι)
    {f : (ι → ZMod 2) → K} (hf : f ∈ squarefreeSpan d) :
    coordinate i * f ∈ squarefreeSpan (d + 1) := by
  classical
  change f ∈ Submodule.span K _ at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨s, hs, rfl⟩
    rw [coordinate_mul_monomial]
    apply Submodule.subset_span
    exact ⟨insert i s, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs), rfl⟩
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro p q _ _ hp hq
    rw [mul_add]
    exact Submodule.add_mem _ hp hq
  · intro c p _ hp
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hp

/-- A Boolean function has degree at most d exactly when it is a linear
combination of squarefree monomials of size at most d. -/
theorem leDeg_iff_mem_squarefreeSpan {d : ℕ} {f : (ι → ZMod 2) → K} :
    LeDeg d f ↔ f ∈ squarefreeSpan d := by
  constructor
  · intro hf
    induction hf with
    | const d c =>
      have h : squarefreeMonomial (K := K) (∅ : Finset ι) ∈ squarefreeSpan d :=
        Submodule.subset_span ⟨∅, Nat.zero_le _, rfl⟩
      rw [squarefreeMonomial, Finset.prod_empty] at h
      have hc : (fun _ : ι → ZMod 2 => c) = c • (1 : (ι → ZMod 2) → K) := by
        funext x
        simp
      rw [hc]
      exact Submodule.smul_mem _ c h
    | add _ _ ihf ihg => exact Submodule.add_mem _ ihf ihg
    | smul c _ ih => exact Submodule.smul_mem _ c ih
    | @lin_mul d f u _ ih =>
      rw [lin_as_sum, Finset.sum_mul]
      apply Submodule.sum_mem
      intro i _
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (coordinate_mul_mem_squarefreeSpan i ih)
  · intro hf
    change f ∈ Submodule.span K _ at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨s, hs, rfl⟩
      exact (leDeg_squarefreeMonomial s).mono hs
    · exact LeDeg.zero _
    · intro p q _ _ hp hq
      exact hp.add hq
    · intro c p _ hp
      exact hp.smul c

end Semaev

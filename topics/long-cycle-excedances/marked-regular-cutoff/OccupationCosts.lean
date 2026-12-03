import OccupationLinear
import OriginalMarkedMass

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real Polynomial CycleProbability

/-- One nonnegative integer coefficient majorant controls ordinary terms and
every marked remainder, which uses a subset of the same pole window. -/
structure OccupationTable (k N M G : ℕ) (C z : ℝ) (a : ℤ) (S : Finset ℤ) where
  linear : ℕ → ℕ
  coeff : ℕ → ℕ
  scale_pos : 0 < G
  linear_zero : linear 0=0
  coeff_zero : coeff 0=G
  bounds : ∀ T ⊆ S, ∀ b ≤ M,
    (binLinear T (fun q => forgetDegree (literalMarkedPrimitive k N C z a q))).coeff b ≤ (linear b:ℝ)/G
  recurrence : ∀ m < M, ∑ ij ∈ antidiagonal m, (ij.1+1)*linear (ij.1+1)*coeff ij.2 ≤
      (m+1)*coeff (m+1)*G

theorem OccupationTable.weighted {k N M G : ℕ} (hk : 0 < k) {C z : ℝ} {a : ℤ} {S : Finset ℤ}
    (table : OccupationTable k N M G C z a S) (T : Finset ℤ) (hT : T ⊆ S)
    (w B : ℕ → ℝ) (hB : ∀ b, 0 ≤ B b)
    (hw : ∀ b t, t ≤ N → 4*t ≤ k*b → k*b ≤ 5*t → w t ≤ if b ≤ M then B b else 0) :
    (∑ t ∈ range (N+1), w t*((markedAbsoluteProduct T k N (occupiedPrimitive k C z a)).eval 1).coeff t) ≤
      ∑ b ∈ range (M+1), B b*((table.coeff b:ℝ)/G) :=
  weighted_occupation_bins T hk table.scale_pos _ _ _ hB hw table.linear table.coeff table.linear_zero
    table.coeff_zero (fun q _ => occupation_small_bin hk (by decide : 0 < 4) C z a q)
    (table.bounds T hT) table.recurrence

theorem OccupationTable.original_cost {k N M G : ℕ} (hk : 2 ≤ k) {C z : ℝ} {a : ℤ} {S : Finset ℤ}
    (table : OccupationTable k N M G C z a S) (w B : ℕ → ℝ) (hw₀ : ∀ t ∈ range (N+1), 0 ≤ w t)
    (hB : ∀ b, 0 ≤ B b)
    (hw : ∀ b t, t ≤ N → 4*t ≤ k*b → k*b ≤ 5*t → w t ≤ if b ≤ M then B b else 0) :
    (∑ t ∈ range (N+1), w t*‖PowerSeries.coeff t (∏ q ∈ S, (1+occupiedPrimitive k C z a q))‖) ≤
      ∑ b ∈ range (M+1), B b*((table.coeff b:ℝ)/G) := by
  apply le_trans _ (table.weighted (by omega) S (fun _ h => h) w B hB hw)
  apply sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (hw₀ t ht)
  exact marked_product_dominates S k N _ (fun q _ s hs =>
    occupied_primitive_below (originalProbability_spec hk) (by omega) hs C z a q) (by have := mem_range.mp ht; omega)

/-- After separating the all-atom contribution, a single marked pole has a
forced degree. Summing the table for its remaining poles gives a star in
that forced degree, while the product coefficients depend only on the center. -/
theorem OccupationTable.original_marked_cost {k N M G : ℕ} (hk : 2 ≤ k) {C z : ℝ} {a : ℤ}
    {S : Finset ℤ} {scale : ℝ} (hs : 0 ≤ scale) (table : OccupationTable k N M G C z a S)
    (B : ℤ → ℕ → ℝ) (hB : ∀ q ∈ S, ∀ b, 0 ≤ B q b)
    (hw : ∀ q ∈ S, ∀ b t, t ≤ N → 4*t ≤ k*b → k*b ≤ 5*t →
      scale*(if k < N-t then ‖PowerSeries.coeff (N-t) (occupiedPrimitive k C z a q)‖ else 0) ≤
        if b ≤ M then B q b else 0) :
    scale*‖PowerSeries.coeff N ((∏ q ∈ S, (1+occupiedPrimitive k C z a q))-
      ∏ q ∈ S, cutoffAtomFactor k (occupiedPrimitive k C z a q))‖ ≤
      ∑ b ∈ range (M+1), (∑ q ∈ S,B q b)*((table.coeff b:ℝ)/G) := by
  let f := occupiedPrimitive k C z a
  let w (q : ℤ) (t : ℕ) := if k < N-t then ‖PowerSeries.coeff (N-t) (f q)‖ else 0
  have h := original_marked_residual_mass (N:=N) (n:=N) hk le_rfl (originalProbability_spec hk) S a C z
  apply (mul_le_mul_of_nonneg_left h hs).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ S, ∑ b ∈ range (M+1), B q b*((table.coeff b:ℝ)/G) := by
      apply sum_le_sum
      intro q hq
      rw [mul_sum]
      simp_rw [←mul_assoc]
      exact table.weighted (by omega) (S.erase q) (erase_subset ..) (fun t => scale*w q t)
        (B q) (hB q hq) (hw q hq)
    _ = _ := by rw [sum_comm]; simp_rw [sum_mul]

#print axioms OccupationTable.original_cost
#print axioms OccupationTable.original_marked_cost
end OpenMathResearch.LongCycleExcedances

import CycleSupport
import ThreeCyclePhysical
import ThreeCycleProducts
import ThreeCycleWeightedSum

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset LongCycleBounds.Band

/-- The two actual factors in a first-companion term approximate the very same
cosine, with the old and residual degree budgets taken at their own lengths. -/
theorem physical_companion_errors {n k i : ℕ} (hn : 251 ≤ n) (h4 : n ≤ 4*k)
    (hi : k ≤ i) (hir : k ≤ n-i) (hin : i ≤ n) {θ : ℝ} (hS : 0 < sin θ)
    (hC : 0 ≤ cos θ) (ha : 6/5 ≤ (n:ℝ)*sin θ^2) :
    let α := (n:ℝ)*θ
    let r := π/sin θ
    let M := scaledMoment r (-exp (-(r*cos θ)))
    |M i-cos ((i:ℝ)*θ)| ≤ (cycleTableBudget n i false:ℝ) ∧
    |twoCycleContrast (sin (α+θ)/sin θ) (sin α/sin θ) M (n-i)-cos ((i:ℝ)*θ)| ≤ (cycleTableBudget n (n-i) true:ℝ) := by
  have old := (three_cycle_physical (m:=i) hn (by omega) hS hC ha ((n:ℝ)*θ)).1
  have res := (three_cycle_physical (m:=n-i) hn (by omega) hS hC ha ((n:ℝ)*θ)).2
  have eqt : (n:ℝ)*θ-((n-i:ℕ):ℝ)*θ = (i:ℝ)*θ := by
    rw [Nat.cast_sub hin]
    ring
  rw [eqt] at res
  exact ⟨old,res⟩

/-- The complete first-companion sum in the actual angular moments. -/
theorem physical_companion_sum {n k : ℕ} (hn : 251 ≤ n) (hk : 0 < k) (h4 : n ≤ 4*k)
    {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ) (ha : 6/5 ≤ (n:ℝ)*sin θ^2) :
    let α := (n:ℝ)*θ
    let r := π/sin θ
    let M := scaledMoment r (-exp (-(r*cos θ)))
    let S := sin θ
    let B (i : ℕ) := 2*cycleRestrict k M i/(i:ℝ)
    let D := cycleRestrict k (twoCycleContrast (sin (α+θ)/S) (sin α/S) M)
    let N := n+1-k-k
    let T (j : ℕ) := (cycleTableBudget n (k+j) false:ℝ)
    let V (j : ℕ) := (cycleTableBudget n (n-(k+j)) true:ℝ)
    3/5*((∑ j ∈ range N, 1/((k+j:ℕ):ℝ))-1/((k:ℝ)*S)) -
      (∑ j ∈ range N, (5/4)/((k+j:ℕ):ℝ)*(T j^2+V j^2+2/5*T j*V j)) ≤ cycleConv B D n := by
  dsimp only
  let α := (n:ℝ)*θ
  let r := π/sin θ
  let M := scaledMoment r (-exp (-(r*cos θ)))
  let d := twoCycleContrast (sin (α+θ)/sin θ) (sin α/sin θ) M
  let B (i : ℕ) := 2*cycleRestrict k M i/(i:ℝ)
  have hb (i : ℕ) (hi : i < k) : B i=0 := by simp [B,cycleRestrict,hi.not_ge]
  have hd (i : ℕ) (hi : i < k) : cycleRestrict k d i=0 := if_neg hi.not_ge
  let N := n+1-k-k
  have bounds (j : ℕ) (hj : j ∈ range N) :
      |M (k+j)-cos (((k+j:ℕ):ℝ)*θ)| ≤ (cycleTableBudget n (k+j) false:ℝ) ∧
      |d (n-(k+j))-cos (((k+j:ℕ):ℝ)*θ)| ≤ (cycleTableBudget n (n-(k+j)) true:ℝ) := by
    have h := mem_range.mp hj
    dsimp only [N] at h
    exact physical_companion_errors (k:=k) (i:=k+j) hn h4 (by omega) (by omega) (by omega) hS hC ha
  have h := three_cycle_weighted_sum k N hk hS _ _ _ _
    (fun j hj => (bounds j hj).1) (fun j hj => (bounds j hj).2)
  change _ ≤ cycleConv B (cycleRestrict k d) n
  rw [cycle_conv_reindex hb hd]
  apply h.trans_eq
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  dsimp only [N] at hj'
  dsimp only [B,cycleRestrict]
  rw [if_pos (show k ≤ k+j by omega),if_pos (show k ≤ n-(k+j) by omega)]
  ring

#print axioms physical_companion_errors
#print axioms physical_companion_sum
end OpenMathResearch.LongCycleExcedances

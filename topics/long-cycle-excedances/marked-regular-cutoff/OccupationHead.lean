import OccupationRow
import OccupationCosts
import ActualWindowError

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability

def occupationOldCost (k n : ℕ) (θ : ℝ) (P : Finset ℤ) (a : ℤ) : ℝ :=
  ∑ t ∈ range (n+2), scaledPoleValueTerm k n t (originalProbability k) θ a * ‖occupiedCoeffAt k t θ P a‖

def occupationJumpCost (k n : ℕ) (θ : ℝ) (P : Finset ℤ) (a : ℤ) : ℝ :=
  ∑ t ∈ range (n+2), scaledRegularTerm k n t (originalProbability k) θ a * ‖occupiedCoeffAt k t θ P a‖

theorem occupation_head_costs {k K n e G : ℕ} (hK : 13 ≤ K) (hKk : K ≤ k)
    (he : 0 < e) (hek : 2*e ≤ k) {u x l θ A : ℝ} (hu : 0 ≤ u) (hx : 0 < x)
    (hS : 0 < sin θ) (hload : u ≤ (n:ℝ)*sin θ^2) (hl : l*(k:ℝ) ≤ n)
    (hX : (n:ℝ) ≤ x*k) (hA : 0 < A) (hAs : A ≤ (k:ℝ)*sin θ)
    (P : Finset ℤ) (a : ℤ)
    (table : OccupationTable k (n+1) ⌊5*(x-1+1/(K:ℝ))⌋₊ G (cos θ) (sin θ) a (P.erase a)) :
    let M := ⌊5*(x-1+1/(K:ℝ))⌋₊
    let g := occupationLength l
    let W := occupationRowKernel e u x l a
    let v (b : ℕ) := (table.coeff b:ℝ)/G
    occupationOldCost k n θ P a ≤ ∑ b ∈ range (M+1), max (occupationProb K) (1/g b)*
        |primitiveOddNumber a| * W b*v b ∧
    occupationJumpCost k n θ P a ≤ ∑ b ∈ range (M+1), occupationRegWeight (g b)*W b/A*v b := by
  let M := ⌊5*(x-1+1/(K:ℝ))⌋₊
  let d := originalProbability k
  let W := occupationRowKernel e u x l a
  have hW (b : ℕ) : 0 ≤ W b := occupation_row_kernel_nonneg e hu hx a b
  have hcost (b t : ℕ) (ht : 4*t ≤ k*b) (hb : k*b ≤ 5*t) :=
    occupation_row_caps hK hKk he hek hu hx hS hload hl hX hA hAs ht hb a
  constructor
  · apply table.original_cost (by omega) (fun t => scaledPoleValueTerm k n t d θ a)
      (fun b => max (occupationProb K) (1/occupationLength l b)*|primitiveOddNumber a| * W b)
    · intro t _; unfold scaledPoleValueTerm; positivity
    · intro b
      exact mul_nonneg (mul_nonneg ((one_div_pos.mpr (occupation_length_pos l b)).le.trans (le_max_right ..))
        (abs_nonneg _)) (hW b)
    · intro b t _ ht hb
      exact (hcost b t ht hb).1
  · apply table.original_cost (by omega) (fun t => scaledRegularTerm k n t d θ a)
      (fun b => occupationRegWeight (occupationLength l b)*W b/A)
    · intro t _; unfold scaledRegularTerm; split <;> positivity
    · intro b
      exact div_nonneg (mul_nonneg (occupation_regular_weight_pos (occupation_length_pos ..)).le (hW b)) hA.le
    · intro b t _ ht hb
      exact (hcost b t ht hb).2

#print axioms occupation_head_costs
end OpenMathResearch.LongCycleExcedances

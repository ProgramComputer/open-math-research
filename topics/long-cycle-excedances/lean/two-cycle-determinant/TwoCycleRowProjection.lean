import TwoCycleRow
import TwoCycleSquare

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset LongCycleBounds.Band

/-- Contrast of adjacent moments of degrees m and m+1 taken at the old
row's phase, so all shared companions use the same linear functional. -/
def twoCycleContrast (u v : ℝ) (M : ℕ → ℝ) (m : ℕ) : ℝ := u*M m-v*M (m+1)

theorem two_cycle_row_projection {n k : ℕ} (hk : 2 ≤ k) (hlo : 2*k ≤ n)
    (hhi : n+1 < 3*k) (r t u v : ℝ) (ht : t ≠ 1) :
    let M := scaledMoment r t
    u*twoCycleNormalizedRow k n r t-v*twoCycleNormalizedRow k (n+1) r t =
      twoCycleContrast u v M n +
        (∑ a ∈ Icc k (n-k), (2/(a:ℝ))*M a*twoCycleContrast u v M (n-a)) -
          v*((2/((n+1-k:ℕ):ℝ))*M (n+1-k)*M k) := by
  dsimp only
  rw [two_cycle_normalized_sum hk (by omega) (by omega) r t ht,
    two_cycle_normalized_sum hk (by omega) hhi r t ht]
  let M := scaledMoment r t
  have hnew : (∑ a ∈ Icc k (n+1-k), (2/(a:ℝ))*M a*M (n+1-a)) =
      (∑ a ∈ Icc k (n-k), (2/(a:ℝ))*M a*M (n+1-a)) +
      (2/((n+1-k:ℕ):ℝ))*M (n+1-k)*M k := by
    rw [show n+1-k=(n-k)+1 by omega,sum_Icc_succ_top (by omega : k ≤ n-k+1)]
    rw [show n+1-(n-k+1)=k by omega]
  change u*(M n+_)-v*(M (n+1)+_) = _
  rw [hnew]
  unfold twoCycleContrast
  rw [mul_add,mul_add,mul_add v,mul_sum,mul_sum]
  have hinner :
      (∑ a ∈ Icc k (n-k),u*(2/(a:ℝ)*M a*M (n-a))) -
      (∑ a ∈ Icc k (n-k),v*(2/(a:ℝ)*M a*M (n+1-a))) =
      ∑ a ∈ Icc k (n-k),2/(a:ℝ)*M a*(u*M (n-a)-v*M (n-a+1)) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro a ha
    have h := (mem_Icc.mp ha).2
    rw [show n+1-a=n-a+1 by omega]
    ring
  linarith only [hinner]

/-- The sum of the companion weights is at most one throughout the
two-cycle band. This coarse estimate avoids a logarithmic endpoint. -/
theorem two_cycle_weight_sum {n k : ℕ} (hk : 0 < k) (hlo : 2*k ≤ n)
    (hhi : n+1 < 3*k) : ∑ a ∈ Icc k (n-k), (1/(a:ℝ)) ≤ 1 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ ∑ _a ∈ Icc k (n-k), 1/(k:ℝ) := by
      apply sum_le_sum
      intro a ha
      exact one_div_le_one_div_of_le hk' (by exact_mod_cast (mem_Icc.mp ha).1)
    _ = (((n-k+1-k:ℕ):ℝ)/(k:ℝ)) := by simp [Nat.card_Icc,div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hk').mpr (by exact_mod_cast (show n-k+1-k ≤ k by omega))

#print axioms two_cycle_row_projection
#print axioms two_cycle_weight_sum
end OpenMathResearch.LongCycleExcedances

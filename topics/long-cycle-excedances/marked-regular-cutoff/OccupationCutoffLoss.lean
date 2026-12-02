import OccupationAtomCost
import OccupationMarkedStar
import RepositoryCutoffJump

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability

def occupationInsertion (k n : ℕ) (θ : ℝ) (a : ℤ) (S : Finset ℤ) : ℝ :=
  ((k:ℝ)/sin θ*|numeratorDiff k (originalProbability k) k| *
    ‖primitiveAngularPole a θ‖^k*|sin ((n:ℝ)*θ)|)*
    ‖PowerSeries.coeff (n+1-k) (∏ q ∈ S,(1+occupiedPrimitive k (cos θ) (sin θ) a q))‖

/-- The actual cutoff insertion is the sum of its all-atom choices and
a remainder with one distinguished regular degree. -/
theorem occupation_insertion_cap {n k : ℕ} (hk : 2 ≤ k) {θ W C D : ℝ}
    (hS : 0 < sin θ) (a : ℤ) (S : Finset ℤ) (hr : ‖primitiveAngularPole a θ‖^k ≤ W)
    (hmarked : let f := occupiedPrimitive k (cos θ) (sin θ) a
      (1/sin θ)*‖PowerSeries.coeff (n+1-k) ((∏ q ∈ S,(1+f q))-∏ q ∈ S,cutoffAtomFactor k (f q))‖ ≤ C)
    (hatom : let f := occupiedPrimitive k (cos θ) (sin θ) a
      (1/sin θ)*‖PowerSeries.coeff (n+1-k) (∏ q ∈ S,cutoffAtomFactor k (f q))‖ ≤ D) :
    occupationInsertion k n θ a S ≤ W*(C+D) := by
  let f := occupiedPrimitive k (cos θ) (sin θ) a
  let T := n+1-k
  let H := ∏ q ∈ S,(1+f q)
  let F := ∏ q ∈ S,cutoffAtomFactor k (f q)
  have he : PowerSeries.coeff T H=PowerSeries.coeff T (H-F)+PowerSeries.coeff T F := by
    rw [map_sub,sub_add_cancel]
  have hn : ‖PowerSeries.coeff T H‖ ≤ ‖PowerSeries.coeff T (H-F)‖+‖PowerSeries.coeff T F‖ := by
    conv_lhs => rw [he]
    exact norm_add_le ..
  have hmass : (1/sin θ)*‖PowerSeries.coeff T H‖ ≤ C+D := by
    apply (mul_le_mul_of_nonneg_left hn (one_div_pos.mpr hS).le).trans
    rw [mul_add]
    exact add_le_add hmarked hatom
  have hd := originalProbability_spec hk
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hsin : |sin ((n:ℝ)*θ)| ≤ 1 := abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩
  unfold occupationInsertion
  rw [hd.numeratorDiff_at_cutoff (by omega),abs_of_nonneg (by positivity)]
  have hcoef : (k:ℝ)/sin θ*(1/k)=1/sin θ := by field_simp
  rw [hcoef]
  calc
    _ = (‖primitiveAngularPole a θ‖^k*|sin ((n:ℝ)*θ)|)*((1/sin θ)*‖PowerSeries.coeff T H‖) := by
      dsimp only [T,H,f]; ring
    _ ≤ W*(C+D) := mul_le_mul
      ((mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hsin).trans hr) hmass
      (mul_nonneg (one_div_pos.mpr hS).le (norm_nonneg _)) ((pow_nonneg (norm_nonneg _) _).trans hr)

#print axioms occupation_insertion_cap
end OpenMathResearch.LongCycleExcedances

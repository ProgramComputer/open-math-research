import OccupationAtom
import OccupationRow
import OccupationCosts

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability

/-- The marked degree loses one power in its radial factor. The minimum
integer cutoff bounds that loss uniformly throughout a slab. -/
theorem occupation_mark_radial {n k s K e : ℕ} (he : 0 < e) (heK : 2*e+1 ≤ K)
    (hKk : K ≤ k) {u x θ g : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hS : 0 < sin θ)
    (hload : u ≤ (n:ℝ)*sin θ^2) (hX : (n:ℝ) ≤ x*(k:ℝ)) (hg : 1 ≤ g)
    (hdeg : g*(k:ℝ) ≤ s) (q : ℤ) :
    ‖primitiveAngularPole q θ‖^(s-1) ≤ occupationKernel e u x (g-1/(K:ℝ)) (primitiveOddNumber q) := by
  have hKR : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hks : k ≤ s := by exact_mod_cast (show (k:ℝ) ≤ s by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) k)).trans hdeg)
  have hKinv : 1/(K:ℝ) ≤ 1 := (div_le_one hKR).mpr (by exact_mod_cast (show 1 ≤ K by omega))
  have hloss : 1 ≤ (1/(K:ℝ))*(k:ℝ) := by
    rw [one_div_mul_eq_div]
    exact (one_le_div hKR).mpr (by exact_mod_cast hKk)
  apply occupation_kernel_of_ratio he (by omega) hx hu (sub_nonneg.mpr (hKinv.trans hg)) hS hload hX _ q
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
  linarith only [hloss,hdeg]

/-- The isolated successor insertion forces the degree of the chosen regular
pole. The maximum useful bin now reserves two cutoff-length blocks. -/
theorem occupation_mark_cap {n k K e t b : ℕ} (he : 0 < e) (hK : 2 ≤ K) (heK : 2*e+1 ≤ K)
    (hKk : K ≤ k) (hkn : k ≤ n+1) {x l u θ A : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hS : 0 < sin θ)
    (hload : u ≤ (n:ℝ)*sin θ^2) (hl : l*(k:ℝ) ≤ n) (hX : (n:ℝ) ≤ x*(k:ℝ))
    (hA : 0 < A) (hAs : A ≤ (k:ℝ)*sin θ) (ht : 4*t ≤ k*b) (hb : k*b ≤ 5*t) (a q : ℤ) :
    let s := n+1-k-t
    let g := occupationLength (l-1) b
    let W := occupationKernel e u x (g-1/(K:ℝ)) (primitiveOddNumber q)
    (1/sin θ)*(if k < s then ‖PowerSeries.coeff s (occupiedPrimitive k (cos θ) (sin θ) a q)‖ else 0) ≤
      (if b ≤ ⌊5*(x-2+1/(K:ℝ))⌋₊ then
        occupationRegWeight g*(W/|primitiveOddNumber q-primitiveOddNumber a|)/A^2 else 0) := by
  let s := n+1-k-t
  let g := occupationLength (l-1) b
  have hk : 2 ≤ k := hK.trans hKk
  have hg := occupation_length_pos (l-1) b
  have hg₁ : 1 ≤ g := le_max_left ..
  have hd := originalProbability_spec hk
  by_cases hs : k < s
  · have hgs : g*(k:ℝ) < s := occupation_forced_length (by omega) hkn hl ht hs
    have hJ : b ≤ ⌊5*(x-2+1/(K:ℝ))⌋₊ := Nat.le_floor (by
      simpa only [Nat.cast_ofNat] using occupation_last_bin (blocks:=2) (by omega : 0 < k) (by omega : 0 < K)
        hKk hX hb (by dsimp only [s] at hs; omega))
    have hW := occupation_mark_radial he heK hKk hx hu hS hload hX hg₁ hgs.le q
    have hv := occupation_regular_at_length hd hk hs hg hgs
    dsimp only
    rw [if_pos hs,if_pos hJ,one_div_mul_eq_div]
    exact occupation_forced_mark hd (by omega) hs.le hS a q hA hAs hv hW
  · dsimp only
    rw [if_neg hs,mul_zero]
    split
    · have hKinv : 1/(K:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < K by omega))).mpr
        (by exact_mod_cast (show 1 ≤ K by omega))
      exact div_nonneg (mul_nonneg (occupation_regular_weight_pos hg).le
        (div_nonneg (occupation_kernel_nonnegative hu hx (sub_nonneg.mpr (hKinv.trans hg₁)) q)
          (abs_nonneg _))) (sq_nonneg _)
    · rfl

#print axioms occupation_mark_radial
#print axioms occupation_mark_cap
end OpenMathResearch.LongCycleExcedances

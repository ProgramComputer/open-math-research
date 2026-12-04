import RegularNumeratorBin
import RepositoryProbabilityBands

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open CycleProbability

/-- The actual old probability at a retained residual degree. -/
theorem occupation_old_probability {k r : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 0 < k) (hr : k ≤ r) {g c : ℝ} (hg : 0 < g) (hgr : g*(k:ℝ) ≤ r)
    (hupper : ∀ j, 2*k ≤ j → (k:ℝ)*d j ≤ c) :
    (k:ℝ)*|cutoffWeight k d r| ≤ max c (1/g) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hrR : (0:ℝ) < r := by exact_mod_cast hk.trans_le hr
  have hpos := lower_half hd hk r hr
  have hpos' : 0 < d r := pos_of_mul_pos_right (by linarith : 0 < (k:ℝ)*d r) hkR.le
  rw [cutoffWeight,if_pos hr,abs_of_pos hpos']
  by_cases hh : 2*k ≤ r
  · exact (hupper r hh).trans (le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    rw [one_cycle hd hr (lt_of_not_ge hh),mul_one_div,div_le_div_iff₀ hrR hg]
    linarith only [hgr]

private theorem positive_degree_probability {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 0 < k) (s : ℕ) (hs : 0 < s) : 0 ≤ (k:ℝ)*d s ∧ (k:ℝ)*d s ≤ 1 := by
  by_cases h : k ≤ s
  · refine ⟨(by linarith only [lower_half hd hk s h]),?_⟩
    apply propagate_upper hd hk (le_refl k) 1 _ s h
    intro r hr h2
    rw [one_cycle hd hr (by omega),mul_one_div,div_le_one (by exact_mod_cast hk.trans_le hr)]
    exact_mod_cast hr
  · simp [hd.small s hs (lt_of_not_ge h)]

/-- The regular cutoff mark has a pointwise saving at any positive real
lower bound for its degree. No estimate for the degree-k atom is used here. -/
theorem occupation_regular_reciprocal {k s : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 2 ≤ k) (hs : k < s) {g : ℝ} (hg : 0 < g) (hgs : g*(k:ℝ) ≤ s) :
    (k:ℝ)^2*|numeratorDiff k d s| ≤ 1/g := by
  obtain ⟨hx,hX⟩ := positive_degree_probability hd (by omega) (s-k) (by omega)
  obtain ⟨hy,hY⟩ := positive_degree_probability hd (by omega) (s-1) (by omega)
  have hdiff : |(k:ℝ)*(d (s-k)-d (s-1))| ≤ 1 := by
    rw [mul_sub]
    exact abs_le.mpr ⟨by linarith only [hx,hY],by linarith only [hy,hX]⟩
  rw [←hd.mul_numeratorDiff hs,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),
    abs_of_nonneg (Nat.cast_nonneg s)] at hdiff
  have h := mul_le_mul_of_nonneg_right hgs (mul_nonneg (Nat.cast_nonneg k) (abs_nonneg (numeratorDiff k d s)))
  apply (le_div_iff₀ hg).mpr
  linarith only [h,hdiff]

/-- The sharper factorial saving applies at every complete residual block,
including when the forced degree is one more than an integral multiple. -/
theorem occupation_regular_factorial {k s j : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 2 ≤ k) (hj : 2 ≤ j) (hjs : j*k < s) :
    (k:ℝ)^2*|numeratorDiff k d s| ≤ 1/(2*(j.factorial:ℝ)) := by
  let h := (s-1)/k
  have hsp : 0 < s := by omega
  have hle : j ≤ h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlo : h*k < s := by have hh := Nat.div_mul_le_self (s-1) k; dsimp only [h]; omega
  have hhi : s ≤ (h+1)*k := by
    have hh := Nat.lt_mul_div_succ (s-1) (by omega : 0 < k)
    have he : (h+1)*k=k*((s-1)/k+1) := Nat.mul_comm ..
    rw [he]; omega
  have hh := hd.numeratorDiff_factorial_block (by omega) (hj.trans hle) hlo hhi
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg (k:ℝ))).trans
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  calc
    _ = 1/(2*(h.factorial:ℝ)) := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le hle) (by norm_num))

/-- Summed bin indices give a lower bound for both residual degrees.
The successor shift is kept explicitly in the regular mark. -/
theorem occupation_residual_geometry {n k t b : ℕ} {l : ℝ}
    (hlo : l*(k:ℝ) ≤ n) (ht : 4*t ≤ k*b) (htn : t ≤ n) :
    (l-(b:ℝ)/4)*(k:ℝ) ≤ ((n-t:ℕ):ℝ) := by
  have h : (4:ℝ)*(t:ℝ) ≤ (k:ℝ)*(b:ℝ) := by exact_mod_cast ht
  rw [Nat.cast_sub htn]
  linarith only [hlo,h]

#print axioms occupation_old_probability
#print axioms occupation_regular_reciprocal
#print axioms occupation_regular_factorial
#print axioms occupation_residual_geometry
end OpenMathResearch.LongCycleExcedances

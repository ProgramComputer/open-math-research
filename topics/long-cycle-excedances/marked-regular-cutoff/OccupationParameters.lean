import OccupationRow
import OccupationCertificate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability OccupationCertificate

/-- Every quantity passed from the slab arithmetic to the analytic proof is
bounded by the actual parameters of the permutation rows. -/
theorem occupation_slab_load (s : Slab) (hs : s.geometry) {n k : ℕ} {θ : ℝ}
    (hK : s.minCutoff ≤ k) (hK' : s.maxCutoff=0 ∨ k ≤ s.maxCutoff)
    (hl : (s.lower:ℝ)*(k:ℝ) ≤ n) (hx : (n:ℝ) ≤ (s.upper:ℝ)*k)
    (hz : 0 < sin θ) (hu : (6/5:ℝ) ≤ (n:ℝ)*sin θ^2)
    (ha : (s.minAngle:ℝ) ≤ (k:ℝ)*sin θ) :
    (s.load:ℝ) ≤ (n:ℝ)*sin θ^2 ∧ (s.angle:ℝ) ≤ (k:ℝ)*sin θ := by
  obtain ⟨hl₂,hlohi,hmin,_,_,hvalid,hu₆,_,_,_⟩ := hs
  have hl₀ : 0 < (s.lower:ℝ) := by exact_mod_cast (show (0:ℚ) < s.lower by linarith)
  have hx₀ : 0 < (s.upper:ℝ) := hl₀.trans_le (by exact_mod_cast hlohi)
  have hk₀ : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hK₀ : (0:ℝ) ≤ s.minCutoff := Nat.cast_nonneg _
  have hu' : (s.load:ℝ) ≤ (n:ℝ)*sin θ^2 := by
    unfold Slab.load
    by_cases h₀ : s.minAngle=0
    · simpa only [if_pos h₀,Rat.cast_div,Rat.cast_ofNat] using hu
    · simp only [if_neg h₀,Rat.cast_max,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_pow,
        Rat.cast_natCast,max_le_iff]
      refine ⟨hu,?_⟩
      rcases hK' with hm₀ | hm₁
      · rw [hm₀,Nat.cast_zero,div_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have hm : (k:ℝ) ≤ s.maxCutoff := by exact_mod_cast hm₁
      apply (div_le_iff₀ (hk₀.trans_le hm)).mpr
      calc
        _ ≤ (s.lower:ℝ)*((k:ℝ)*sin θ)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2) hl₀.le
        _ = ((s.lower:ℝ)*k)*(k:ℝ)*sin θ^2 := by ring
        _ ≤ ((n:ℝ)*(s.maxCutoff:ℝ))*sin θ^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hl hm hk₀.le (Nat.cast_nonneg n)) (sq_nonneg _)
        _ = _ := by ring
  refine ⟨hu',?_⟩
  obtain ⟨_,hvalid'⟩ := hvalid
  rcases hvalid' with hmin | hrad
  · exact le_trans (by exact_mod_cast hmin : (s.angle:ℝ) ≤ s.minAngle) ha
  · have hrad' : (s.angle:ℝ)^2*(s.upper:ℝ) ≤ (s.load:ℝ)*(s.minCutoff:ℝ) := by exact_mod_cast hrad
    have hub : (s.load:ℝ)*(s.minCutoff:ℝ) ≤ ((k:ℝ)*sin θ)^2*(s.upper:ℝ) := by
      calc
        _ ≤ ((n:ℝ)*sin θ^2)*(k:ℝ) := mul_le_mul hu' (by exact_mod_cast hK) hK₀ (by positivity)
        _ ≤ (((s.upper:ℝ)*k)*sin θ^2)*(k:ℝ) := by gcongr
        _ = _ := by ring
    have hsq := (mul_le_mul_iff_left₀ hx₀).mp (hrad'.trans hub)
    nlinarith only [hsq,mul_nonneg hk₀.le hz.le,sq_nonneg (s.angle:ℝ)]

theorem occupation_slab_baseline (s : Slab) {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hl : (s.lower:ℝ)*(k:ℝ) ≤ n) :
    (s.baseline:ℝ) < 2*(k:ℝ)*originalProbability k n := by
  have hd := originalProbability_spec hk
  unfold Slab.baseline
  split
  · push_cast
    linarith only [lower_half hd (by omega : 0 < k) n hn]
  · rename_i h
    have hl₃ : (3:ℝ) ≤ (s.lower:ℝ) := by exact_mod_cast (le_of_not_gt h)
    have hn₃ : 3*k ≤ n := by exact_mod_cast (mul_le_mul_of_nonneg_right hl₃ (Nat.cast_nonneg (α:=ℝ) k)).trans hl
    push_cast
    linarith only [original_lower547 hk hn₃]

#print axioms occupation_slab_load
#print axioms occupation_slab_baseline
end OpenMathResearch.LongCycleExcedances

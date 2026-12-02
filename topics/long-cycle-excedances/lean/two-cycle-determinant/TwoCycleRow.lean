import LongCycleBounds.BandMoments
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Polynomial LongCycles LongCycleBounds.Band

/-- Use the old size times its factorial-normalized row on each side.
The single-cycle contribution is then exactly the principal scaled moment. -/
def twoCycleNormalizedRow (k m : ℕ) (r t : ℝ) : ℝ :=
  r^m*((enumerator m k).eval t/(1-t)^m)/(2*(m-1).factorial)

private theorem reflect_companion (n k : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ Icc k (n-k), f (n-a) = ∑ a ∈ Icc k (n-k), f a := by
  apply sum_bij' (fun a _ => n-a) (fun a _ => n-a)
  all_goals intros a ha; obtain ⟨_,_⟩ := mem_Icc.mp ha
  all_goals first | exact mem_Icc.mpr ⟨by omega,by omega⟩ | congr 1 <;> omega

/-- Reflection of the companion cycle eliminates the old-size dependence
of every interior weight, including the equal-size case. -/
theorem two_cycle_normalized_sum {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hmax : n < 3*k) (r t : ℝ) (ht : t ≠ 1) :
    twoCycleNormalizedRow k n r t = scaledMoment r t n +
      ∑ a ∈ Icc k (n-k), (2/(a:ℝ))*scaledMoment r t a*scaledMoment r t (n-a) := by
  let M := scaledMoment r t
  let f (a : ℕ) := (1/(a:ℝ))*M a*M (n-a)
  have h := scaled_deformed_eval hk hkn 1 r t ht
  unfold twoCycleNormalizedRow
  rw [actual_band_row hk hkn hmax,eval_mul,eval_X,h,one_mul]
  congr 1
  calc
    _ = ∑ a ∈ Icc k (n-k), (f a+f (n-a)) := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
      have han : a ≤ n := by omega
      have ha₀ : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
      have hb₀ : ((n-a:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show n-a ≠ 0 by omega)
      have ht' : (n:ℝ) = (a:ℝ)+((n-a:ℕ):ℝ) := by exact_mod_cast (show n=a+(n-a) by omega)
      dsimp only [f,M]
      rw [show n-(n-a)=a by omega]
      field_simp [ha₀,hb₀]
      linear_combination ht' * scaledMoment r t a * scaledMoment r t (n-a)
    _ = _ := by
      rw [sum_add_distrib,reflect_companion,←two_mul,mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp only [f,M]
      ring

#print axioms two_cycle_normalized_sum
end OpenMathResearch.LongCycleExcedances

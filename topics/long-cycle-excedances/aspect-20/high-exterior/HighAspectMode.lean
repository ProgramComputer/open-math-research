import IntermediateBinomialPeak
import ColorLoadGrid

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

/-- Uniform grid mass at all moderate cutoffs with aspect at least twenty. -/
theorem high_aspect_moderate_grid {n k p : ℕ} (hp : 0 < p) (hk : 26 ≤ k) (hn : 20*k ≤ n) :
    (∑ j ∈ range (p+1), colorLoad n (k-1) ((j:ℝ)/p)) ≤
      (p:ℝ)/((n:ℝ)+1)+(43/100)/sqrt (k:ℝ) := by
  apply color_load_grid_mass hp (by omega) (by omega)
  let d := k-1
  let b := n-d
  have hd : 0<d := by dsimp [d]; omega
  have hb : 0<b := by dsimp [d,b]; omega
  have K : (26:ℝ)≤k := by exact_mod_cast hk
  have N : (20:ℝ)*k ≤ n := by exact_mod_cast hn
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have dR : (d:ℝ) = (k:ℝ)-1 := by dsimp [d]; rw [Nat.cast_sub (by omega),Nat.cast_one]
  have bR : (b:ℝ) = (n:ℝ)-d := by dsimp [b]; rw [Nat.cast_sub (by omega)]
  have kd : sqrt (k:ℝ) ≤ (51/50)*sqrt (d:ℝ) := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by rw [mul_pow,sq_sqrt (by positivity),dR]; linarith only [K]⟩
  have nb : sqrt (n:ℝ) ≤ (103/100)*sqrt (b:ℝ) := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by rw [mul_pow,sq_sqrt (by positivity),bR,dR]; linarith only [N,K]⟩
  let v := colorLoad n d ((d:ℝ)/n)
  have vpos : 0≤v := color_load_nonneg _ _ (by positivity)
    ((div_le_one npos).mpr (by exact_mod_cast (show d≤n by dsimp [d];omega)))
  have mode := binomial_mode_two_fifths hd hb (show d+b=n by dsimp [b];omega)
  have ratio : 1-(d:ℝ)/n=(b:ℝ)/n := by rw [bR]; field_simp
  have expr : v=(n.choose d:ℝ)*((d:ℝ)/n)^d*((b:ℝ)/n)^b := by
    unfold v colorLoad
    rw [ratio]
    dsimp only [b]
    ring
  rw [←expr] at mode
  have sB : 0<sqrt (b:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hb)
  have sud : (5/2)*sqrt (d:ℝ)*v ≤ 103/100 := by
    apply (mul_le_mul_iff_left₀ sB).mp
    linarith only [mode.trans nb]
  apply (le_div_iff₀ (sqrt_pos.mpr (by positivity))).mpr
  change v*sqrt (k:ℝ) ≤ 43/100
  have hmul := mul_le_mul_of_nonneg_right kd vpos
  linarith only [hmul,sud]

#print axioms high_aspect_moderate_grid
end OpenMathResearch.LongCycleExcedances

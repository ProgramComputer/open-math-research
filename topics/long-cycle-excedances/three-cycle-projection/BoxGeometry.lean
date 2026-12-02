import Subdivision
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset

/-- The exact fraction i/n lies above the left edge of the bin minus 1/n
and below the right edge, for every individual subcell. -/
theorem subdivision_cell_geometry {n g : ℕ} (hn : 0 < n) (hg : 0 < g)
    (i : Fin n) (s : Fin g) :
    let j := (commonSubdivision n g (i,s)).1.val
    (j:ℚ)/(g:ℚ)-1/(n:ℚ) ≤ (i.val:ℚ)/(n:ℚ) ∧
      (i.val:ℚ)/(n:ℚ) < ((j:ℚ)+1)/(g:ℚ) := by
  let j := (commonSubdivision n g (i,s)).1.val
  have pos : (0:ℚ) < n := by exact_mod_cast hn
  have pg : (0:ℚ) < g := by exact_mod_cast hg
  have l : j*n ≤ s.val+g*i.val := Nat.div_mul_le_self _ _
  have r : s.val+g*i.val < (j+1)*n := by
    simpa only [j,commonSubdivision_first,Nat.mul_comm n] using Nat.lt_mul_div_succ (s.val+g*i.val) hn
  have sl : s.val < g := s.isLt
  have hlo : j*n ≤ g+g*i.val := by omega
  have hhi : g*i.val < (j+1)*n := by omega
  have hlo' : (j:ℚ)*(n:ℚ) ≤ (g:ℚ)+(g:ℚ)*(i.val:ℚ) := by exact_mod_cast hlo
  have hhi' : (g:ℚ)*(i.val:ℚ) < ((j:ℚ)+1)*(n:ℚ) := by exact_mod_cast hhi
  constructor
  · change (j:ℚ)/(g:ℚ)-1/(n:ℚ) ≤ (i.val:ℚ)/(n:ℚ)
    calc
      _ = ((j:ℚ)*(n:ℚ)-(g:ℚ))/((g:ℚ)*(n:ℚ)) := by field_simp
      _ ≤ ((g:ℚ)*(i.val:ℚ))/((g:ℚ)*(n:ℚ)) :=
        div_le_div_of_nonneg_right (by linarith only [hlo']) (mul_nonneg pg.le pos.le)
      _ = _ := by field_simp
  · exact (div_lt_div_iff₀ pos pg).mpr (by linarith only [hhi'])

/-- A lower rational bin endpoint supplies a safe exponent for a physical degree. -/
theorem lower_ratio_exponent {n m : ℕ} (hn : 0 < n) {q : ℚ} (hq : 0 ≤ q)
    (h : q*(n:ℚ) ≤ (m:ℚ)) : ⌊96*q⌋₊ ≤ 96*m/n := by
  apply (Nat.le_div_iff_mul_le hn).mpr
  have hd := Nat.floor_le (by positivity : 0 ≤ 96*q)
  have hi := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℚ) n)
  have hr : (⌊96*q⌋₊:ℚ)*(n:ℚ) ≤ 96*(m:ℚ) := by linarith only [hi,h]
  exact_mod_cast hr

/-- Reflection in the companion interval gets a lower bound for its harmonic
mass without a logarithmic approximation. -/
theorem companion_reciprocal_pair {n i : ℕ} (hi : 0 < i) (hI : i < n) :
    4/(n:ℝ) ≤ 1/(i:ℝ)+1/((n-i:ℕ):ℝ) := by
  have hpos : (0:ℝ) < i := by exact_mod_cast hi
  have hn : (0:ℝ) < n := by exact_mod_cast (hi.trans hI)
  have hsub : (0:ℝ) < (n:ℝ)-(i:ℝ) := sub_pos.mpr (by exact_mod_cast hI)
  rw [Nat.cast_sub hI.le]
  field_simp
  nlinarith only [sq_nonneg ((n:ℝ)-2*(i:ℝ))]

#print axioms subdivision_cell_geometry
#print axioms lower_ratio_exponent
#print axioms companion_reciprocal_pair
end OpenMathResearch.LongCycleExcedances

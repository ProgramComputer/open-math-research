import BinomialColorLoad
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

/-- At small cutoffs every interior grid point has a suppressed lower tail.
This holds uniformly in the number of colors. -/
theorem high_aspect_small_load_grid {n p k : ℕ} (hn : 1000≤n) (hp : 0<p)
    (hm : 4*p^2≤n) (hk : 2≤k) (hK : k≤25) :
    (∑ j ∈ range (p+1), colorLoad n (k-1) ((j:ℝ)/p)) ≤
      (2:ℝ)^24/(2^31-1) := by
  have P : (0:ℝ)<p := Nat.cast_pos.mpr hp
  have N : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (4:ℝ)*p^2 ≤ n := by exact_mod_cast hm
  have hp31 : 62*(p:ℝ) ≤ n := by
    nlinarith only [hsq,N,sq_nonneg ((p:ℝ)-31/2)]
  let r := exp (-((n:ℝ)/(2*p)))
  have rpos : 0<r := exp_pos _
  have rcap : r ≤ (1:ℝ)/2^31 := by
    dsimp only [r]
    rw [exp_neg,one_div]
    apply inv_anti₀ (by norm_num)
    calc
      (2:ℝ)^31 ≤ (exp 1)^31 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
      _ ≤ _ := by
        rw [←exp_nat_mul]
        apply exp_le_exp.mpr
        apply (le_div_iff₀ (by positivity)).mpr
        norm_num
        linarith only [hp31]
  have dpos : 0 < k-1 := by omega
  have H (j : ℕ) (hj : 0<j) (hjp : j≤p) :
      colorLoad n (k-1) ((j:ℝ)/p) ≤ 2^24*r^j := by
    let x := (j:ℝ)/p
    have X : 0≤x := by dsimp [x]; positivity
    have xu : x≤1 := (div_le_one P).mpr (by exact_mod_cast hjp)
    have B := single_le_sum (s:=range (n+1))
      (f:=fun i => (1/2:ℝ)^i*colorLoad n i x)
      (fun i _ => mul_nonneg (by positivity) (color_load_nonneg _ _ X xu))
      (mem_range.mpr (by omega : k-1<n+1))
    rw [color_load_tilt] at B
    have tilt : (1/2:ℝ)*x+(1-x) = 1-x/2 := by ring
    rw [tilt] at B
    have one : 1-x/2 ≤ exp (-(x/2)) := by linarith only [add_one_le_exp (-(x/2))]
    have expo := pow_le_pow_left₀ (by linarith only [xu] : 0≤1-x/2) one n
    have rewriteExp : (exp (-(x/2)))^n = r^j := by
      dsimp only [r,x]
      rw [←exp_nat_mul,←exp_nat_mul]
      congr 1
      ring
    rw [rewriteExp] at expo
    have cap := B.trans expo
    have two := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : k-1≤24)
    calc
      _ ≤ (2:ℝ)^(k-1)*r^j := by
        have hmul := mul_le_mul_of_nonneg_left cap (by positivity : (0:ℝ)≤2^(k-1))
        simpa only [←mul_assoc,←mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul] using hmul
      _ ≤ _ := mul_le_mul_of_nonneg_right two (pow_nonneg rpos.le _)
  have z : colorLoad n (k-1) ((0:ℝ)/p) = 0 := by simp [colorLoad,zero_pow dpos.ne']
  rw [sum_range_succ']
  simp only [Nat.cast_zero,z,add_zero]
  calc
    _ ≤ ∑ j ∈ range p, (2:ℝ)^24 * r^(j+1) :=
      sum_le_sum fun j hj => H (j+1) (by omega) (mem_range.mp hj)
    _ = (2:ℝ)^24 * (r * ∑ i ∈ range p, r^i) := by
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      have geom := geom_sum_mul r p
      have pos : 0 < 1-r := by linarith only [rcap]
      have g : (∑ i ∈ range p, r^i)*(1-r) ≤ 1 := by nlinarith only [geom,pow_nonneg rpos.le p]
      have hsum := (le_div_iff₀ pos).mpr g
      have rc : r/(1-r) ≤ (1:ℝ)/(2^31-1) := by
        apply (div_le_div_iff₀ pos (by norm_num)).mpr
        linarith only [rcap]
      have a := (mul_le_mul_of_nonneg_left hsum rpos.le).trans
        (show r*(1/(1-r))≤1/(2^31-1) by simpa only [mul_one_div] using rc)
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ)≤2^24)

#print axioms high_aspect_small_load_grid
end OpenMathResearch.LongCycleExcedances

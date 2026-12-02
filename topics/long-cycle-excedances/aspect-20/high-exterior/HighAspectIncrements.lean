import HighAspectMode
import HighAspectSmallLoad
import GridColorIncrement
import WeightedOriginalRatios
import SmallRowFarColor
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Finset Real LongCycles OpenMathResearch.LongCycleExcedances OpenMathResearch.FiniteIncrement
open private full_grid_eq_physical from GridColorIncrement

private theorem transform_error {n p : ℕ} (hn : 1000 ≤ n) (hn' : n < 10000)
    (hp : 0 < p) (hm : 4*p^2 ≤ n) :
    2*((n:ℝ)+1)*p*(1-1/(p:ℝ))^(n+1) < 1/100000 ∧
    2*(n:ℝ)*p*(1-1/(p:ℝ))^n < 1/100000 := by
  have P : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have P1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have N : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have U : (n:ℝ)+1 ≤ 10000 := by exact_mod_cast (show n+1 ≤ 10000 by omega)
  have S : (4:ℝ)*p^2 ≤ n := by exact_mod_cast hm
  have p50 : (p:ℝ) ≤ 50 := by nlinarith only [S,U,sq_nonneg ((p:ℝ)-50)]
  have sep : 62*(p:ℝ) ≤ n := by nlinarith only [S,N,sq_nonneg ((p:ℝ)-31/2)]
  have base : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_one P).mpr P1)
  have B : 1-1/(p:ℝ) ≤ exp (-(1/(p:ℝ))) := by linarith only [add_one_le_exp (-(1/(p:ℝ)))]
  have decay := pow_le_pow_left₀ base B n
  rw [←exp_nat_mul] at decay
  have expo : exp ((n:ℝ)* -(1/(p:ℝ))) ≤ (1:ℝ)/2^62 := by
    rw [show (n:ℝ)* -(1/(p:ℝ))= -(n/p) by ring,exp_neg,one_div]
    apply inv_anti₀ (by norm_num)
    calc
      (2:ℝ)^62 ≤ (exp 1)^62 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
      _ ≤ _ := by
        rw [←exp_nat_mul]
        apply exp_le_exp.mpr
        apply (le_div_iff₀ P).mpr
        norm_num
        exact sep
  have e := decay.trans expo
  have suc : (1-1/(p:ℝ))^(n+1) ≤ (1-1/(p:ℝ))^n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg base _) (by linarith only [one_div_pos.mpr P])
  have fac := mul_le_mul U p50 (by positivity : (0:ℝ) ≤ p) (by norm_num : (0:ℝ) ≤ 10000)
  have cap := mul_le_mul (show 2*((n:ℝ)+1)*p ≤ 1000000 by linarith only [fac])
    (suc.trans e) (pow_nonneg base _) (by norm_num)
  have cap' := mul_le_mul (show 2*(n:ℝ)*p ≤ 1000000 by nlinarith only [fac,P.le])
    e (pow_nonneg base _) (by norm_num)
  have tiny : (1000000:ℝ)*(1/2^62) < 1/100000 := by norm_num
  exact ⟨cap.trans_lt tiny,cap'.trans_lt tiny⟩

/-- Every near successor increment, normalized by any exterior-center
denominator, has absolute upper margin strictly below 57/100. -/
theorem original_high_aspect_relative_step {n k p q : ℕ} (hn : 1000 ≤ n) (hn' : n < 10000)
    (hk : 2 ≤ k) (aspect : 20*k ≤ n) (hp : 0 < p) (hq : 0 < q)
    (mesh : 4*p^2 ≤ n) (center : q ≤ ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊+1) :
    let δ := (p:ℝ)*(gridAlpha (n+1) k p-gridAlpha n k p);
    -(1/1000:ℝ) < δ/gridAlpha n k q ∧ δ/gridAlpha n k q < 57/100 := by
  let H := ⌊(7/20:ℝ)*sqrt (n:ℝ)⌋₊
  let A := gridAlpha n k q
  let δ := (p:ℝ)*(gridAlpha (n+1) k p-gridAlpha n k p)
  have N : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have K : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have Q : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have Asp : (20:ℝ)*k ≤ n := by exact_mod_cast aspect
  have r := sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have sz : sqrt (n:ℝ) < 100 := by
    have z : (n:ℝ) < 10000 := by exact_mod_cast hn'
    nlinarith only [r,z,sq_nonneg (sqrt (n:ℝ)-100)]
  have hc : H < 35 := by
    apply (Nat.floor_lt (by positivity : 0 ≤ (7/20:ℝ)*sqrt (n:ℝ))).mpr
    norm_num
    linarith only [sz]
  have q35 : (q:ℝ) ≤ 35 := by exact_mod_cast (show q ≤ 35 by change q ≤ H+1 at center;omega)
  have j := small_row_exterior_near_neighbor (h:=H) (by omega : 251 ≤ n) (le_refl _)
  have qfl : q ≤ ⌊sqrt (n:ℝ)/2⌋₊ := by change q ≤ H+1 at center;omega
  have qs : (q:ℝ) ≤ sqrt (n:ℝ)/2 := (Nat.cast_le.mpr qfl).trans (Nat.floor_le (by positivity))
  have qq := pow_le_pow_left₀ Q.le qs 2
  have qm : (4:ℝ)*q^2 ≤ n := by nlinarith only [qq,r]
  have lower := original_weighted_lower_envelope (n:=n) (by omega) hk (by omega) hq (by exact_mod_cast qm)
  change min 1 ((n:ℝ)/(k*q))/5 ≤ A at lower
  have den := mul_pos K Q
  have m := mul_le_mul_of_nonneg_left q35 K.le
  have floor : 4/35 ≤ A := by
    have v : (4/7:ℝ) ≤ (n:ℝ)/(k*q) := (le_div_iff₀ den).mpr (by linarith only [m,Asp])
    exact (show 4/35 ≤ min 1 ((n:ℝ)/(k*q))/5 from by
      have t := le_min (by norm_num : (4/7:ℝ) ≤ 1) v
      linarith only [t]).trans lower
  have fpos : 0 < A := by linarith only [floor]
  have s := grid_alpha_step (n:=n) (k:=k) hk (by omega) hp
  rw [←full_grid_eq_physical hp (by omega : 0 < k-1) (by omega : k-1 < n)] at s
  have e := transform_error hn hn' hp mesh
  change -(1/1000:ℝ) < δ/A ∧ δ/A < 57/100
  constructor
  · apply (lt_div_iff₀ fpos).mpr
    dsimp only [δ]
    linarith only [floor,s.1,e.1]
  apply (div_lt_iff₀ fpos).mpr
  dsimp only [δ]
  by_cases tiny : k ≤ 25
  · have g := high_aspect_small_load_grid hn hp mesh hk tiny
    linarith only [s.2,e.2,g,floor]
  have g := high_aspect_moderate_grid hp (by omega : 26 ≤ k) aspect
  have S : (4:ℝ)*p^2 ≤ n := by exact_mod_cast mesh
  have frac : (p:ℝ)/((n:ℝ)+1) ≤ 1/62 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [S,N,sq_nonneg ((p:ℝ)-31/2)]
  by_cases modest : k ≤ 80
  · have ks : (k:ℝ) ≤ 80 := by exact_mod_cast modest
    have ksq : (k:ℝ)^2 ≤ 4*n := by nlinarith only [mul_le_mul_of_nonneg_left ks K.le,Asp]
    have ksq' : (k:ℝ) ≤ 2*sqrt (n:ℝ) := by
      rw [←sqrt_sq K.le]
      calc
        _ ≤ sqrt (4*(n:ℝ)) := sqrt_le_sqrt ksq
        _ = _ := by rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4)];norm_num
    have prod := mul_le_mul ksq' qs Q.le (by positivity : (0:ℝ) ≤ 2*sqrt (n:ℝ))
    have left : 1 ≤ (n:ℝ)/(k*q) := (le_div_iff₀ den).mpr (by nlinarith only [prod,r])
    rw [min_eq_left left] at lower
    have K26 : (26:ℝ) ≤ k := by exact_mod_cast (show 26 ≤ k by omega)
    have root : 5 ≤ sqrt (k:ℝ) := (le_sqrt (by norm_num) K.le).mpr (by linarith only [K26])
    have rat : (43/100:ℝ)/sqrt (k:ℝ) ≤ 43/500 := (div_le_iff₀ (sqrt_pos.mpr K)).mpr (by linarith only [root])
    linarith only [s.2,e.2,g,frac,rat,lower]
  · have K81 : (81:ℝ) ≤ k := by exact_mod_cast (show 81 ≤ k by omega)
    have root : 9 ≤ sqrt (k:ℝ) := (le_sqrt (by norm_num) K.le).mpr (by linarith only [K81])
    have rat : (43/100:ℝ)/sqrt (k:ℝ) ≤ 43/900 := (div_le_iff₀ (sqrt_pos.mpr K)).mpr (by linarith only [root])
    linarith only [s.2,e.2,g,frac,rat,floor]

#print axioms original_high_aspect_relative_step
end RepositoryQuotientAudit

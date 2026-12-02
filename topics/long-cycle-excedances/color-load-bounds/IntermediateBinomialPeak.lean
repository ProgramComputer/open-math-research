import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

-- Retaining the Stirling limit in the modal-mass argument of Bowen Zuo,
-- BandBinomial.lean, gives a rational factor of 5/2 at the mode.
private def remainder (n : ℕ) : ℝ := Stirling.stirlingSeq n * √2

private theorem remainder_ge {n : ℕ} (hn : 0 < n) : 5/2 ≤ remainder n := by
  have h := mul_le_mul_of_nonneg_right (Stirling.sqrt_pi_le_stirlingSeq hn.ne') (sqrt_nonneg 2)
  apply le_trans _ h
  rw [← sqrt_mul pi_pos.le, Real.le_sqrt (by norm_num) (by positivity)]
  linarith only [pi_gt_d2]

private theorem remainder_antitone {a n : ℕ} (ha : 0 < a) (hn : a ≤ n) :
    remainder n ≤ remainder a := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact mul_le_mul_of_nonneg_right (Stirling.stirlingSeq'_antitone (show a ≤ n by omega)) (sqrt_nonneg 2)

private theorem scaled_factorial {n : ℕ} (hn : 0 < n) :
    (n.factorial:ℝ)*(exp 1)^n = remainder n * √(n:ℝ)*(n:ℝ)^n := by
  unfold remainder Stirling.stirlingSeq
  rw [sqrt_mul (by norm_num : 0 ≤ (2:ℝ)), div_pow]
  field_simp

/-- At the binomial mode, the normalized mass is at most
two fifths of the reciprocal standard deviation. -/
theorem binomial_mode_two_fifths {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a+b=n) :
    (5/2:ℝ)*√(a:ℝ)*√(b:ℝ)*((n.choose a:ℝ)*((a:ℝ)/n)^a*((b:ℝ)/n)^b) ≤ √(n:ℝ) := by
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn0
  have choose : (n.choose a:ℝ)*a.factorial*b.factorial=n.factorial := by
    exact_mod_cast (show n.choose a*a.factorial*b.factorial = n.factorial by
      simpa only [show n-a=b by omega] using Nat.choose_mul_factorial_mul_factorial (show a≤n by omega))
  have fact : (n.choose a:ℝ)*(remainder a*√(a:ℝ)*(a:ℝ)^a)*(remainder b*√(b:ℝ)*(b:ℝ)^b)
        = remainder n*√(n:ℝ)*(n:ℝ)^n := by
    rw [← scaled_factorial ha, ← scaled_factorial hb, ← scaled_factorial hn0, ← hn, pow_add, hn]
    linear_combination ((exp 1)^a*(exp 1)^b)*choose
  have hrem : 0 < remainder a := lt_of_lt_of_le (by norm_num) (remainder_ge ha)
  let mass := (n.choose a:ℝ)*√(a:ℝ)*(a:ℝ)^a*√(b:ℝ)*(b:ℝ)^b
  have ml : 5/2 * mass ≤ remainder b * mass :=
    mul_le_mul_of_nonneg_right (remainder_ge hb) (by dsimp [mass]; positivity)
  have mr := mul_le_mul_of_nonneg_right (remainder_antitone ha (show a ≤ n by omega))
    (show (0:ℝ) ≤ √(n:ℝ)*(n:ℝ)^n by positivity)
  have unscaled : (5/2:ℝ)*mass ≤ √(n:ℝ)*(n:ℝ)^n := by
    apply (mul_le_mul_iff_right₀ hrem).mp
    dsimp only [mass] at ml ⊢
    linarith only [mul_le_mul_of_nonneg_left ml hrem.le, fact,mr]
  apply (mul_le_mul_iff_left₀ (pow_pos hnR n)).mp
  calc
    _ = (5/2:ℝ)*mass := by
      dsimp only [mass]
      rw [show (n:ℝ)^n=(n:ℝ)^a*(n:ℝ)^b by rw [←pow_add,hn],div_pow,div_pow]
      field_simp
    _ ≤ _ := unscaled

private theorem mode_bound_of_root_ratios {n k : ℕ} {A B : ℝ}
    (hk : 2 ≤ k) (hn : k ≤ n)
    (hA : √(k:ℝ) ≤ A * √((k-1:ℕ):ℝ))
    (hB : √(n:ℝ) ≤ B * √((n-(k-1):ℕ):ℝ)) :
    let d := k-1
    (n.choose d:ℝ)*((d:ℝ)/n)^d*(1-(d:ℝ)/n)^(n-d) ≤ ((2/5)*A*B)/√(k:ℝ) := by
  let d := k-1
  let b := n-d
  have hd : 0 < d := by dsimp [d]; omega
  have hb : 0 < b := by dsimp [b,d]; omega
  have hs : d+b=n := by dsimp [b,d]; omega
  have hbn : (b:ℝ) = (n:ℝ)-(d:ℝ) := by dsimp [b]; rw [Nat.cast_sub (by omega)]
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkR : 0 < √(k:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have A0 : 0 ≤ A := (pos_of_mul_pos_left (hkR.trans_le hA) (sqrt_nonneg _)).le
  have ratio : 1-(d:ℝ)/n=(b:ℝ)/n := by rw [hbn]; field_simp
  let v := (n.choose d:ℝ)*((d:ℝ)/n)^d*((b:ℝ)/n)^b
  have v0 : 0 ≤ v := by dsimp only [v]; positivity
  have mode := binomial_mode_two_fifths hd hb hs
  change (5/2:ℝ)*√(d:ℝ)*√(b:ℝ)*v ≤ √(n:ℝ) at mode
  have vg : v*√(d:ℝ) ≤ B/(5/2) := by
    apply (mul_le_mul_iff_left₀ (sqrt_pos.mpr (Nat.cast_pos.mpr hb))).mp
    linarith only [mode.trans hB]
  change (n.choose d:ℝ)*((d:ℝ)/n)^d*(1-(d:ℝ)/n)^b ≤ _
  rw [ratio]
  apply (le_div_iff₀ hkR).mpr
  change v*√(k:ℝ) ≤ _
  calc
    _ ≤ A * (v*√(d:ℝ)) := by
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hA v0
    _ ≤ A * (B/(5/2)) := mul_le_mul_of_nonneg_left vg A0
    _ = _ := by ring

/-- In the intermediate sector the peak of Bin(n,(k-1)/n) is at most .47/√k. -/
theorem intermediate_mode_bound {n k : ℕ} (hk : 50 ≤ k) (hn : 4*k ≤ n) :
    let d := k-1
    (n.choose d:ℝ)*((d:ℝ)/n)^d*(1-(d:ℝ)/n)^(n-d) ≤ (47/100)/√(k:ℝ) := by
  have hd : (((k-1:ℕ):ℝ)) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hb : (((n-(k-1):ℕ):ℝ)) = (n:ℝ)-((k-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]
  have nums : (50:ℝ) ≤ k := by exact_mod_cast hk
  have cuts : (4:ℝ)*k ≤ n := by exact_mod_cast hn
  have kd : √(k:ℝ) ≤ (81/80)*√((k-1:ℕ):ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity), hd]; linarith only [nums]⟩
  have nb : √(n:ℝ) ≤ (37/32)*√((n-(k-1):ℕ):ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity), hb, hd]; linarith only [cuts,nums]⟩
  exact (mode_bound_of_root_ratios (by omega) (by omega) kd nb).trans
    (div_le_div_of_nonneg_right (by norm_num) (sqrt_nonneg _))

/-- The same modal mass bound from the two-cycle threshold, with a larger
cutoff allowing tighter control of the adjustment from k-1 to k. -/
theorem intermediate_mode_bound_two_cycles_of_cutoff {n k : ℕ} (hk : 250 ≤ k) (hn : 2*k ≤ n) :
    let d := k-1
    (n.choose d:ℝ)*((d:ℝ)/n)^d*(1-(d:ℝ)/n)^(n-d) ≤ (57/100)/√(k:ℝ) := by
  have hd : (((k-1:ℕ):ℝ)) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hb : (((n-(k-1):ℕ):ℝ)) = (n:ℝ)-((k-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]
  have nums : (250:ℝ) ≤ k := by exact_mod_cast hk
  have cuts : (2:ℝ)*k ≤ n := by exact_mod_cast hn
  have kd : √(k:ℝ) ≤ (1003/1000)*√((k-1:ℕ):ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity), hd]; linarith only [nums]⟩
  have nb : √(n:ℝ) ≤ (99/70)*√((n-(k-1):ℕ):ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity), hb, hd]; linarith only [cuts,nums]⟩
  exact (mode_bound_of_root_ratios (by omega) (by omega) kd nb).trans
    (div_le_div_of_nonneg_right (by norm_num) (sqrt_nonneg _))

theorem intermediate_mode_bound_two_cycles {n k : ℕ} (hk : 1500 ≤ k) (hn : 2*k ≤ n) :
    let d := k-1
    (n.choose d:ℝ)*((d:ℝ)/n)^d*(1-(d:ℝ)/n)^(n-d) ≤ (57/100)/√(k:ℝ) :=
  intermediate_mode_bound_two_cycles_of_cutoff (by omega) hn


#print axioms binomial_mode_two_fifths
#print axioms intermediate_mode_bound
#print axioms intermediate_mode_bound_two_cycles_of_cutoff
#print axioms intermediate_mode_bound_two_cycles
end OpenMathResearch.LongCycleExcedances

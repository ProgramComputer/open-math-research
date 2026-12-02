import ActualWindowError
import HighAngleStarMass
import HighAngleCoefficientMass

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open CycleProbability Finset Real

private theorem prob_unit {k r : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k) (hr : 0 < r) :
    0 ≤ (k:ℝ)*d r ∧ (k:ℝ)*d r ≤ 1 := by
  by_cases h : r < k
  · simp [hd.small r hr h]
  have hk' : 0 < k := by omega
  have hkr : (0:ℝ) < k := by exact_mod_cast hk'
  have hlow := lower_half hd hk' r (by omega)
  refine ⟨by linarith,?_⟩
  by_cases hr' : 2*k ≤ r
  · have hu := upper61 hd hk r hr'
    linarith
  rw [one_cycle (r:=r) hd (by omega) (by omega),mul_one_div,div_le_one (by positivity)]
  exact_mod_cast (show k ≤ r by omega)

private theorem cutoff_unit {k r : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k) :
    0 ≤ (k:ℝ)*cutoffWeight k d r ∧ (k:ℝ)*cutoffWeight k d r ≤ 1 := by
  by_cases h : k ≤ r
  · rw [cutoffWeight,if_pos h]
    exact prob_unit hd hk (by omega)
  · simp [cutoffWeight,h]

private theorem abs_regular {k r : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k) (hr : k < r) :
    (k:ℝ)*|numeratorDiff k d r| ≤ 1/(r:ℝ) := by
  obtain ⟨h₀,h₁⟩ := prob_unit hd hk (r:=r-k) (by omega)
  obtain ⟨h₂,h₃⟩ := prob_unit hd hk (r:=r-1) (by omega)
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  apply (le_div_iff₀ hr').mpr
  calc
    _ = (k:ℝ)*|(r:ℝ)*numeratorDiff k d r| := by rw [abs_mul,abs_of_pos hr']; ring
    _ = |(k:ℝ)*d (r-k)-(k:ℝ)*d (r-1)| := by
      rw [hd.mul_numeratorDiff hr,←mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ k by positivity)]
    _ ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩

private theorem sine_inverse {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) : 1/sin θ ≤ 13/5 := by
  exact (div_le_iff₀ (by linarith : 0 < sin θ)).mpr (by linarith)

private theorem cutoff_sine_load {k : ℕ} (hk : 13 ≤ k) {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) :
    5 ≤ (k:ℝ)*sin θ := by
  have hkr : (13:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith only [hS,mul_nonneg (sub_nonneg.mpr hkr) (show 0 ≤ sin θ by linarith)]

private theorem abs_sin_le_one (x : ℝ) : |sin x| ≤ 1 := abs_le.mpr ⟨neg_one_le_sin x,sin_le_one x⟩

private theorem scaled_regular_bound {k n t : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k)
    {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (a : ℤ) {L : ℝ} (hL : 0 < L)
    (hload : k < n+1-t → L ≤ ((n+1-t:ℕ):ℝ)*sin θ) :
    scaledRegularTerm k n t d θ a ≤ (1/L)*angularPoleRatio θ a ^ k := by
  have hS' : 0 < sin θ := by linarith
  by_cases h : k < n+1-t
  · rw [scaledRegularTerm,if_pos h]
    have hb := abs_regular hd hk h
    have hc : (k:ℝ)/sin θ*|numeratorDiff k d (n+1-t)| ≤ 1/L := by
      calc
        _ = ((k:ℝ)*|numeratorDiff k d (n+1-t)|)/sin θ := by ring
        _ ≤ (1/((n+1-t:ℕ):ℝ))/sin θ := div_le_div_of_nonneg_right hb hS'.le
        _ = 1/(((n+1-t:ℕ):ℝ)*sin θ) := by ring
        _ ≤ _ := one_div_le_one_div_of_le hL (hload h)
    let ρ := angularPoleRatio θ a
    have hpow : ρ^(n+1-t) ≤ ρ^k :=
      pow_le_pow_of_le_one (norm_nonneg _) (high_angle_ratio_le_one hS' a) (by omega)
    change (k:ℝ)/sin θ*|numeratorDiff k d (n+1-t)| * ρ^(n+1-t)*|sin ((n:ℝ)*θ)| ≤ _
    have hρ₀ : 0 ≤ ρ := norm_nonneg _
    have hscale : 0 ≤ (k:ℝ)/sin θ * |numeratorDiff k d (n+1-t)| :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg k) hS'.le) (abs_nonneg _)
    exact (mul_le_of_le_one_right (mul_nonneg hscale (pow_nonneg hρ₀ _)) (abs_sin_le_one _)).trans
      (mul_le_mul hc hpow (pow_nonneg hρ₀ _) (by positivity))
  · rw [scaledRegularTerm,if_neg h]
    unfold angularPoleRatio
    positivity

private theorem scaled_regular_five {k n t : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k)
    {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (a : ℤ) :
    scaledRegularTerm k n t d θ a ≤ angularPoleRatio θ a ^ k / 5 := by
  rw [←one_div_mul_eq_div]
  apply scaled_regular_bound hd hk hS a (by norm_num)
  intro h
  have hcast : (k:ℝ) ≤ ((n+1-t:ℕ):ℝ) := by exact_mod_cast h.le
  exact (cutoff_sine_load hk hS).trans (mul_le_mul_of_nonneg_right hcast (by linarith))

private theorem scaled_regular_zero {k n : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k)
    (hn : 19*k ≤ n) {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (a : ℤ) :
    scaledRegularTerm k n 0 d θ a ≤ angularPoleRatio θ a ^ k / 95 := by
  rw [←one_div_mul_eq_div]
  apply scaled_regular_bound hd hk hS a (by norm_num)
  intro _
  have hnk : 19*(k:ℝ) ≤ ((n+1-0:ℕ):ℝ) := by exact_mod_cast (show 19*k ≤ n+1-0 by omega)
  have hprod := mul_le_mul_of_nonneg_right hnk (show 0 ≤ sin θ by linarith)
  nlinarith only [hprod,cutoff_sine_load hk hS]

private theorem scaled_value_bound {k n t : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k)
    {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (a : ℤ) :
    scaledPoleValueTerm k n t d θ a ≤ (2*(13/5):ℝ)*angularPoleRatio θ a ^ k := by
  have hS' : 0 < sin θ := by linarith
  by_cases ht : k ≤ n-t
  · let w := pairedPoleDenom (cos θ) (sin θ) a
    let ρ := angularPoleRatio θ a
    have hw : w ≠ 0 := pairedPoleDenom_ne_zero _ hS'.ne' _
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    have hρ1 := high_angle_ratio_le_one hS' a
    have hc := cutoff_unit (r:=n-t) hd hk
    have hc' : 0 ≤ cutoffWeight k d (n-t) :=
      nonneg_of_mul_nonneg_right hc.1 (by exact_mod_cast (show 0 < k by omega))
    have he : n+1-t = (n-t)+1 := by omega
    have hs : ‖w*(sin ((n:ℝ)*θ+θ):ℂ)-(sin ((n:ℝ)*θ):ℂ)‖ ≤ ‖w‖+1 := by
      apply (norm_sub_le _ _).trans
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_sin_le_one _) (norm_nonneg w))
        (abs_sin_le_one _)
    have hzero : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hcancel : ρ*(‖w‖+1) = 1+ρ := by
      change ‖w⁻¹‖*(‖w‖+1) = 1+‖w⁻¹‖
      rw [norm_inv,mul_add,mul_one,inv_mul_cancel₀ hzero]
    have hpair : ρ^(n+1-t)*(‖w‖+1) ≤ 2*ρ^k := by
      rw [he,pow_succ,mul_assoc,hcancel]
      have hp := pow_le_pow_of_le_one hρ0 hρ1 ht
      calc
        _ ≤ ρ^k * 2 := mul_le_mul hp (by linarith) (by linarith) (pow_nonneg hρ0 _)
        _ = _ := mul_comm _ _
    have hsc : (k:ℝ)/sin θ*cutoffWeight k d (n-t) ≤ 13/5 := by
      rw [div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right hc.2 hS'.le).trans (sine_inverse hS)
    unfold scaledPoleValueTerm
    dsimp only
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc']
    change (k:ℝ)/sin θ*(ρ^(n+1-t)*cutoffWeight k d (n-t)*_) ≤ _
    calc
      _ = ((k:ℝ)/sin θ*cutoffWeight k d (n-t)) * (ρ^(n+1-t)*‖w*(sin ((n:ℝ)*θ+θ):ℂ)-(sin ((n:ℝ)*θ):ℂ)‖) := by ring
      _ ≤ (13/5:ℝ)*(2*ρ^k) := mul_le_mul hsc ((mul_le_mul_of_nonneg_left hs (pow_nonneg hρ0 _)).trans hpair)
        (by positivity) (by norm_num)
      _ = _ := by ring
  · rw [scaledPoleValueTerm,cutoffWeight,if_neg ht]
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,norm_zero]
    unfold angularPoleRatio
    positivity

private theorem literal_mass {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k) (N : ℕ)
    {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (A : Finset ℤ) (a : ℤ) :
    ∑ t ∈ range (N+1), ‖occupiedCoeffAt k t θ A a‖ ≤ 9/5 := by
  simpa [occupiedCoeffAt] using
    (occupied_coefficient_tilt hd (show 0 < k by omega) A (cos θ) (sin θ) a N (base:=1) le_rfl).trans
      (high_angle_literal_product_caps hd hk hS A a N).2.1

private theorem principal_tail_mass {k : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k) (N : ℕ)
    {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (A : Finset ℤ) (a : ℤ) (ha : a=0 ∨ a= -1) :
    ∑ t ∈ range N, ‖occupiedCoeffAt k (t+1) θ A a‖ ≤ 1/3 := by
  have h := occupied_positive_coefficient_mass hd (show 0 < k by omega) A (cos θ) (sin θ) a N
    ((high_angle_literal_product_caps hd hk hS A a N).1 ha)
  change _ ≤ (4/3:ℝ)-1 at h
  convert h using 1 <;> norm_num [occupiedCoeffAt]

theorem high_angle_principal_part {k n : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k)
    (hn : 19*k ≤ n) {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (A : Finset ℤ) :
    2*(547/1000:ℝ)-2/3 ≤ 2*(k:ℝ)*(principalCenteredRow k n d θ A).re := by
  let w := pairedPoleDenom (cos θ) (sin θ) 0
  let q (t : ℕ) := occupiedCoeffAt k t θ A 0
  let f (t : ℕ) := (cutoffWeight k d (n-t):ℂ)*(q t*w^t)
  have h0 : f 0 = (d n:ℂ) := by
    have hz : q 0 = 1 := occupied_product_constant hd (by omega) A (cos θ) (sin θ) 0
    simp only [f,Nat.sub_zero,hz,pow_zero,mul_one,cutoffWeight,if_pos (show k ≤ n by omega)]
  have hw : ‖w‖ = 1 := principal_angular_unit θ
  have ht (t : ℕ) : -‖q t‖ ≤ (k:ℝ)*(f t).re := by
    have hb : (k:ℝ)*‖f t‖ ≤ ‖q t‖ := by
      have hu := cutoff_unit (r:=n-t) hd hk
      have hcut : 0 ≤ cutoffWeight k d (n-t) :=
        nonneg_of_mul_nonneg_right hu.1 (by exact_mod_cast (show 0 < k by omega))
      simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcut,norm_pow,hw,one_pow,mul_one]
      rw [←mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) hu.2
    have hre : -‖f t‖ ≤ (f t).re := (abs_le.mp (Complex.abs_re_le_norm _)).1
    have hbound := mul_le_mul_of_nonneg_left hre (show (0:ℝ) ≤ k by positivity)
    linarith only [hb,hbound]
  have hmass := principal_tail_mass hd hk n hS A 0 (Or.inl rfl)
  change ∑ t ∈ range n, ‖q (t+1)‖ ≤ 1/3 at hmass
  have htail := sum_le_sum (s:=range n) (fun t _ => ht (t+1))
  rw [sum_neg_distrib,←mul_sum] at htail
  have hl := lower547 hd (show 0 < k by omega) n (by omega)
  change _ ≤ 2*(k:ℝ)*(∑ t ∈ range (n+1), f t).re
  rw [sum_range_succ',h0,Complex.add_re,Complex.ofReal_re]
  have hre : (∑ t ∈ range n, f (t+1)).re = ∑ t ∈ range n, (f (t+1)).re :=
    map_sum Complex.reAddGroupHom (fun t => f (t+1)) (range n)
  rw [hre]
  linarith only [hl,htail,hmass]

theorem high_angle_far_value {k n : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k)
    {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (A : Finset ℤ) :
    finiteNonprincipalValueCost k n d θ A ≤ 2*(13/5)*(9/5)/60 := by
  let T := (A.erase 0).erase (-1)
  unfold finiteNonprincipalValueCost
  change (∑ a ∈ T, ∑ t ∈ range (n+2), scaledPoleValueTerm k n t d θ a * ‖occupiedCoeffAt k t θ A a‖) ≤ _
  have hpoint (a : ℤ) :
      (∑ t ∈ range (n+2), scaledPoleValueTerm k n t d θ a * ‖occupiedCoeffAt k t θ A a‖) ≤
        2*(13/5)*(9/5)*angularPoleRatio θ a ^ k := by
    apply (sum_le_sum (g:=fun t => (2*(13/5)*angularPoleRatio θ a ^ k)*‖occupiedCoeffAt k t θ A a‖) ?_).trans
    · rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (literal_mass hd hk (n+1) hS A a) (by unfold angularPoleRatio; positivity)).trans_eq (by ring)
    · intro t _
      exact mul_le_mul_of_nonneg_right (scaled_value_bound hd hk hS a) (norm_nonneg _)
  apply (sum_le_sum (s:=T) (fun a _ => hpoint a)).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (high_angle_far_power hk hS T (by simp [T]) (by simp [T]))
    (by norm_num : (0:ℝ) ≤ 2*(13/5)*(9/5))).trans_eq (by ring)

theorem high_angle_regular {k n : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k)
    (hn : 19*k ≤ n) {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (A : Finset ℤ) :
    finiteRegularCost k n d θ A ≤ 2/95 + 2/15 + (9/5)/(5*60) := by
  let R (a : ℤ) := ∑ t ∈ range (n+2), scaledRegularTerm k n t d θ a*‖occupiedCoeffAt k t θ A a‖
  have hpt (a : ℤ) : R a ≤ (9/5)/5*angularPoleRatio θ a ^ k := by
    unfold R
    apply (sum_le_sum (g:=fun t => (angularPoleRatio θ a ^ k/5)*‖occupiedCoeffAt k t θ A a‖) ?_).trans
    · rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (literal_mass hd hk (n+1) hS A a) (by unfold angularPoleRatio; positivity)).trans_eq (by ring)
    · intro t _
      exact mul_le_mul_of_nonneg_right (scaled_regular_five hd hk hS a) (norm_nonneg _)
  have hnear (a : ℤ) (ha : a=0 ∨ a= -1) : R a ≤ 1/95+1/15 := by
    have hρ := high_angle_principal_ratio_one θ a ha
    have hz : occupiedCoeffAt k 0 θ A a = 1 := occupied_product_constant hd (by omega) A (cos θ) (sin θ) a
    have hr := scaled_regular_zero hd hk hn hS a
    rw [hρ,one_pow] at hr
    have hp (t : ℕ) : scaledRegularTerm k n (t+1) d θ a ≤ 1/5 := by
      simpa only [hρ,one_pow] using (scaled_regular_five (n:=n) (t:=t+1) hd hk hS a)
    unfold R
    rw [sum_range_succ',hz,norm_one,mul_one]
    have hc := sum_le_sum (s:=range (n+1)) (fun t _ => mul_le_mul_of_nonneg_right (hp t)
      (norm_nonneg (occupiedCoeffAt k (t+1) θ A a)))
    rw [←mul_sum] at hc
    have hm := mul_le_mul_of_nonneg_left (principal_tail_mass hd hk (n+1) hS A a ha)
      (by norm_num : (0:ℝ) ≤ 1/5)
    linarith only [hr,hc,hm]
  change ∑ a ∈ A, R a ≤ _
  rw [high_angle_split_poles]
  have hm := sum_le_sum (s:=A ∩ highAnglePrincipalPoles) (fun a ha => hnear a (by simpa [highAnglePrincipalPoles] using (mem_inter.mp ha).2))
  have hcard : ((A ∩ highAnglePrincipalPoles).card:ℝ) ≤ 2 := by exact_mod_cast high_angle_principal_card A
  have hnear' : ∑ a ∈ A ∩ highAnglePrincipalPoles, R a ≤ 2/95+2/15 := by
    rw [sum_const,nsmul_eq_mul] at hm
    linarith only [hm,hcard]
  have hf := sum_le_sum (s:=(A.erase 0).erase (-1)) (fun a _ => hpt a)
  rw [←mul_sum] at hf
  have hpow := high_angle_far_power hk hS ((A.erase 0).erase (-1)) (by simp) (by simp)
  linarith only [hnear',hf,hpow]

theorem high_angle_cutoff_jump {k n : ℕ} {d : ℕ → ℝ} (hd : Spec k d) (hk : 13 ≤ k)
    (hn : 19*k ≤ n) {θ : ℝ} (hS : (5:ℝ)/13 ≤ sin θ) (A : Finset ℤ) :
    finiteCutoffJump k n d θ A ≤ (13/5)*(2+1/60)/160 := by
  have hS' : 0 < sin θ := by linarith
  have hkr : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ht : 18*k ≤ n+1-k := by omega
  unfold finiteCutoffJump
  apply (sum_le_sum (g:=fun a => (13/5)*(1/160)*angularPoleRatio θ a^k) ?_).trans
  · rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (high_angle_power_sum hk hS A)
      (by norm_num : (0:ℝ) ≤ (13/5)*(1/160))).trans_eq (by ring)
  · intro a _
    have hh := occupied_high_coefficient hd (show 0 < k by omega) ht A (cos θ) (sin θ) a
      (high_angle_literal_product_caps hd hk hS A a (n+1-k)).2.2
    rw [hd.numeratorDiff_at_cutoff (by omega),abs_of_nonneg (by positivity)]
    have he : (k:ℝ)/sin θ*(1/(k:ℝ)) = 1/sin θ := by field_simp [hkr.ne',hS'.ne']
    rw [he]
    change ((1/sin θ)*angularPoleRatio θ a^k*|sin ((n:ℝ)*θ)|)*_ ≤ _
    have hm := mul_le_mul_of_nonneg_right (sine_inverse hS) (pow_nonneg (show 0 ≤ angularPoleRatio θ a from norm_nonneg _) k)
    have hsin : ((1/sin θ)*angularPoleRatio θ a^k)*|sin ((n:ℝ)*θ)| ≤ (1/sin θ)*angularPoleRatio θ a^k :=
      mul_le_of_le_one_right (by unfold angularPoleRatio; positivity) (abs_sin_le_one _)
    exact (mul_le_mul (hsin.trans hm) hh (norm_nonneg _) (by unfold angularPoleRatio; positivity)).trans_eq (by ring)

#print axioms high_angle_principal_part
#print axioms high_angle_far_value
#print axioms high_angle_regular
#print axioms high_angle_cutoff_jump
end OpenMathResearch.LongCycleExcedances

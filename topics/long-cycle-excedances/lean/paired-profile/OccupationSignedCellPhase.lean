import OccupationSignedPhase

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real

/-- The checker bounds the cubic loss on the whole angular cell using the
minimum size and aspect. The reflected pole has no cubic loss. -/
theorem centered_principal_cell_phase_interval {k n r j : ℕ}
    (hkn : 0 < k) (hj : 1 ≤ j)
    {q : ℤ} (hq : q ≠ 0) {θ L U D₀ D₁ N₀ N₁ piUpper : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ < π/2) (hpiUpper : π ≤ piUpper)
    (hL0 : 0 < L) (hL : L ≤ (n:ℝ)/k) (hU : (n:ℝ)/k ≤ U)
    (hN0 : 0 < N₀) (hn0 : N₀ ≤ n) (hn1 : (n:ℝ) ≤ N₁)
    (hD0 : 0 ≤ D₀) (hd0 : D₀ ≤ ((j+1:ℕ):ℝ)/k)
    (hd1 : ((j+1:ℕ):ℝ)/k ≤ D₁)
    (hθ0 : (r:ℝ)/n ≤ θ/π) (hθ1 : θ/π ≤ ((r+1:ℕ):ℝ)/n) :
    let p := |2*(q:ℝ)+1|
    let d := 2*|(q:ℝ)|
    let E := if q = -1 then 0 else D₁*(p^3/3)*piUpper^2*((r+1:ℕ):ℝ)^3/(L*N₀^2)
    d*D₀*(r:ℝ)/U - p*(r:ℝ)/N₀ - E ≤ centeredPrincipalPhase j θ q/π ∧
      centeredPrincipalPhase j θ q/π ≤
        d*D₁*((r+1:ℕ):ℝ)/L - p*((r+1:ℕ):ℝ)/N₁ := by
  let p := |2*(q:ℝ)+1|
  let d := 2*|(q:ℝ)|
  let s := ((j+1:ℕ):ℝ)
  let a := (r:ℝ)
  let b := ((r+1:ℕ):ℝ)
  let E := if q = -1 then 0 else D₁*(p^3/3)*piUpper^2*b^3/(L*N₀^2)
  have hn : 0 < (n:ℝ) := hN0.trans_le hn0
  have hk : 0 < (k:ℝ) := by exact_mod_cast hkn
  have hU0 : 0 < U := (hL0.trans_le hL).trans_le hU
  have hN1 : 0 < N₁ := hn.trans_le hn1
  have hD1 : 0 ≤ D₁ := hD0.trans (hd0.trans hd1)
  have hp : 0 ≤ p := by positivity
  have hd : 0 ≤ d := by positivity
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hd2 : 2 ≤ d := by
    have hq1 : (1:ℤ) ≤ |q| := Int.add_one_le_iff.mpr (abs_pos.mpr hq)
    have hq1R : (1:ℝ) ≤ |(q:ℝ)| := by exact_mod_cast hq1
    dsimp [d]
    linarith
  have hpd : p ≤ d+1 := by
    dsimp [p,d]
    simpa only [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),abs_one] using
      abs_add_le (2*(q:ℝ)) 1
  have hs : 2 ≤ s := by
    dsimp [s]
    exact_mod_cast (show 2 ≤ j+1 by omega)
  have hslope : 0 ≤ d*s-p := by nlinarith only [hs,hd2,hpd,mul_nonneg hd (sub_nonneg.mpr hs)]
  have hlo : d*D₀*a/U - p*a/N₀ ≤ (d*s-p)*(a/n) := by
    have hds : D₀/U ≤ s/n := by
      calc
        _ ≤ D₀/((n:ℝ)/k) := div_le_div_of_nonneg_left hD0 (by positivity) hU
        _ ≤ (s/k)/((n:ℝ)/k) := div_le_div_of_nonneg_right hd0 (by positivity)
        _ = _ := by field_simp
    have hfirst := mul_le_mul_of_nonneg_left hds (mul_nonneg hd ha)
    have hsecond := div_le_div_of_nonneg_left (mul_nonneg hp ha) hN0 hn0
    calc
      _ = (d*a)*(D₀/U)-p*a/N₀ := by ring
      _ ≤ (d*a)*(s/n)-p*a/n := sub_le_sub hfirst hsecond
      _ = _ := by ring
  have hhi : (d*s-p)*(b/n) ≤ d*D₁*b/L - p*b/N₁ := by
    have hds : s/n ≤ D₁/L := by
      calc
        _ = (s/k)/((n:ℝ)/k) := by field_simp
        _ ≤ D₁/((n:ℝ)/k) := div_le_div_of_nonneg_right hd1 (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left hD1 hL0 hL
    have hfirst := mul_le_mul_of_nonneg_left hds (mul_nonneg hd hb)
    have hsecond := div_le_div_of_nonneg_left (mul_nonneg hp hb) hn hn1
    calc
      _ = (d*b)*(s/n)-p*b/n := by ring
      _ ≤ (d*b)*(D₁/L)-p*b/N₁ := sub_le_sub hfirst hsecond
      _ = _ := by ring
  have hmain := centered_principal_phase_bounds j hq hθ hθ'
  change (d*s-p)*θ-(j:ℝ)*(p*θ)^3/3 ≤ _ ∧ _ ≤ (d*s-p)*θ at hmain
  have hup := div_le_div_of_nonneg_right hmain.2 pi_pos.le
  rw [mul_div_assoc] at hup
  refine ⟨?_,hup.trans ((mul_le_mul_of_nonneg_left hθ1 hslope).trans hhi)⟩
  have hnom := hlo.trans (mul_le_mul_of_nonneg_left hθ0 hslope)
  change d*D₀*a/U - p*a/N₀ - E ≤ _
  by_cases hq' : q = -1
  · have hp1 : p=1 := by norm_num [p,hq']
    have hd' : d=2 := by norm_num [d,hq']
    have he : centeredPrincipalPhase j θ q/π = (d*s-p)*(θ/π) := by
      rw [hq',centered_principal_phase_reflected j hθ hθ',hp1,hd']
      dsimp [s]
      push_cast
      ring
    rw [he,show E=0 by simp [E,hq'],sub_zero]
    exact hnom
  · have hjN : (j:ℝ) ≤ D₁*(n/L) := by
      have hsk : s ≤ D₁*k := (div_le_iff₀ hk).mp hd1
      have hkN : (k:ℝ) ≤ n/L := (le_div_iff₀ hL0).mpr (by
        have he := (le_div_iff₀ hk).mp hL
        simpa [mul_comm] using he)
      have hjs : (j:ℝ) ≤ s := by
        dsimp [s]
        exact_mod_cast (show j ≤ j+1 by omega)
      exact hjs.trans (hsk.trans (mul_le_mul_of_nonneg_left hkN hD1))
    have hpos : 0 ≤ θ/π := div_nonneg hθ pi_pos.le
    have hcube := pow_le_pow_left₀ hpos hθ1 3
    have hpi := pow_le_pow_left₀ pi_pos.le hpiUpper 2
    have hunit : (n:ℝ)⁻¹^2 ≤ N₀⁻¹^2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hn.le) ((inv_le_inv₀ hn hN0).mpr hn0) 2
    have hdefect : (j:ℝ)*(p*θ)^3/3/π ≤ E := by
      rw [show E=D₁*(p^3/3)*piUpper^2*b^3/(L*N₀^2) by simp [E,hq']]
      calc
        _ = (p^3/3)*((j:ℝ)*π^2*(θ/π)^3) := by field_simp [pi_ne_zero]
        _ ≤ (p^3/3)*(D₁*(n/L)*piUpper^2*(b/n)^3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hjN hpi (sq_nonneg _) (by positivity))
              hcube (by positivity) (by positivity)) (by positivity)
        _ = (p^3/3)*(D₁*piUpper^2*b^3/L*(n:ℝ)⁻¹^2) := by
          field_simp [hn.ne',hL0.ne']
        _ ≤ (p^3/3)*(D₁*piUpper^2*b^3/L*N₀⁻¹^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hunit (by positivity))
            (by positivity)
        _ = _ := by field_simp [hN0.ne',hL0.ne']
    have hdown := div_le_div_of_nonneg_right hmain.1 pi_pos.le
    rw [sub_div,mul_div_assoc] at hdown
    exact (sub_le_sub hnom hdefect).trans hdown

#print axioms centered_principal_cell_phase_interval
end OpenMathResearch.LongCycleExcedances

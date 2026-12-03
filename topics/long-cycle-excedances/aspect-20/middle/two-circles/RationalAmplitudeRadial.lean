import RationalAmplitudeScalarRead
import IntermediateTwoCircles

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude
open Finset Real

/-- The actual cutoff degrees, with the two circle radii expressed in units of
the principal radius. -/
def radialAmplitudeCost (k : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (k-1), c (j+1)*((1+3/(k:ℝ))^(j+1)+1)

/-- A circle with a positive pole gap and the strict old-size radial budget. -/
def TwoCircleBudget (n k : ℕ) (s r cost : ℝ) : Prop :=
  ∃ R δ : ℝ, r < R ∧ R ≤ (1+3/(k:ℝ))*r ∧ 0 < δ ∧ δ ≤ 1/2 ∧
    (∀ w : ℂ, ‖w‖ = R → ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖) ∧
    (2*r/((π/r)*δ))*exp cost*(r/R)^n < exp (-5)

/-- A strict radial estimate for a circle with uniform separation from
all signed poles. The divisor adjusts the normalized prefactor. -/
def TwoCircleBudgetAt (n k prefactorDivisor : ℕ) (s r cost margin : ℝ) : Prop :=
  ∃ R δ : ℝ, r < R ∧ R ≤ (1+3/(k:ℝ))*r ∧ 0 < δ ∧ δ ≤ 1/2 ∧
    (∀ w : ℂ, ‖w‖ = R → ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖) ∧
    (2*r/((π/r)*δ))/(prefactorDivisor:ℝ)*exp cost*(r/R)^n < exp (-margin)

private theorem radius_penalty {box : ScalarBox} {n k sizeFloor aspect : ℕ} {s r R : ℝ}
    (hk₀ : 8 ≤ k) (hk₁ : box.firstCutoff ≤ k) (hk₂ : k ≤ box.lastCutoff)
    (hn : sizeFloor ≤ n) (haspect : aspect*k ≤ n)
    (hs : 0 ≤ s) (hs₁ : (box.firstHeight:ℝ)/2 ≤ s)
    (hr : 0 < r) (hrsq : r^2 = s^2+π^2) (hphase : 1 ≤ (n:ℝ)*(π/r)^2)
    (hR : (1+(gain box.isolated:ℝ)/(k:ℝ))*r ≤ R) :
    (box.penaltyLowerAt sizeFloor aspect:ℝ) ≤ (n:ℝ)*log (R/r) := by
  let g : ℝ := (gain box.isolated:ℝ)
  let a : ℝ := (box.firstHeight:ℝ)/2
  let c : ℝ := (piUpper:ℝ)
  have gpos : 0 < g := by
    unfold g gain
    split <;> norm_num
  have kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have k₁ : (box.firstCutoff:ℝ) ≤ k := by exact_mod_cast hk₁
  have k₂ : (k:ℝ) ≤ box.lastCutoff := by exact_mod_cast hk₂
  have fpos : 0 ≤ (box.firstCutoff:ℝ) := by positivity
  have hn' : (sizeFloor:ℝ) ≤ n := by exact_mod_cast hn
  have asp' : (aspect:ℝ)*k ≤ n := by exact_mod_cast haspect
  have hR' : 1+g/(k:ℝ) ≤ R/r := (le_div_iff₀ hr).2 hR
  have hlog : g/(k+g/2) ≤ log (R/r) := by
    have h₀ := le_log_one_add_of_nonneg (div_nonneg gpos.le kpos.le)
    have he : g/(k+g/2) = 2*(g/k)/(g/k+2) := by
      field_simp [show g/k+2 ≠ 0 by positivity, show (k:ℝ)+g/2 ≠ 0 by positivity]
      ring
    rw [he]
    exact h₀.trans (Real.log_le_log (by positivity) hR')
  have hphase' : 1+s^2/π^2 ≤ n := by
    have h1 := (le_div_iff₀ (sq_pos_of_pos hr)).1 (by
      simpa only [div_pow, ←mul_div_assoc] using hphase)
    rw [one_mul,hrsq] at h1
    have h2 := (div_le_iff₀ (sq_pos_of_pos pi_pos)).2 h1
    simpa only [add_div,div_self (pow_ne_zero _ pi_ne_zero),add_comm] using h2
  have haπ : a/c ≤ s/π :=
    div_le_div₀ hs hs₁ pi_pos pi_enclosure.2
  have haπ_sq := pow_le_pow_left₀ (show 0 ≤ a/c from div_nonneg (by positivity) (by norm_num [c,piUpper])) haπ 2
  simp only [div_pow] at haπ_sq
  have hnmin : max (sizeFloor:ℝ) (1+a^2/c^2) ≤ (n:ℝ) :=
    max_le hn' ((add_le_add_right haπ_sq 1).trans hphase')
  have bridge :
      max (max (sizeFloor:ℝ) (1+a^2/c^2)*g/((box.lastCutoff:ℝ)+g/2))
        ((aspect:ℝ)*(box.firstCutoff:ℝ)*g/((box.firstCutoff:ℝ)+g/2))
        = (box.penaltyLowerAt sizeFloor aspect:ℝ) := by
    unfold ScalarBox.penaltyLowerAt penaltyAt
    push_cast
    dsimp only [a,c,g]
    simp only [div_pow,div_div]
    norm_num
  rw [←bridge]
  apply max_le
  · calc
      _ ≤ (n:ℝ)*g/((k:ℝ)+g/2) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnmin gpos.le)
        · positivity
        · exact add_le_add_left k₂ _
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
  · have mono : ((box.firstCutoff:ℝ)*g)/((box.firstCutoff:ℝ)+g/2)
          ≤ (k:ℝ)*g/((k:ℝ)+g/2) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith only [mul_nonneg (sq_nonneg g) (sub_nonneg.mpr k₁)]
    calc
      _ = (aspect:ℝ)*(((box.firstCutoff:ℝ)*g)/((box.firstCutoff:ℝ)+g/2)) := by ring
      _ ≤ (aspect:ℝ)*((k:ℝ)*g/((k:ℝ)+g/2)) := mul_le_mul_of_nonneg_left mono (Nat.cast_nonneg _)
      _ = ((aspect:ℝ)*(k:ℝ))*(g/((k:ℝ)+g/2)) := by ring
      _ ≤ (n:ℝ)*(g/((k:ℝ)+g/2)) := mul_le_mul_of_nonneg_right asp' (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)


private theorem isolated_above {box : ScalarBox} {k : ℕ} {s r : ℝ}
    (hk₀ : 8 ≤ k) (hfirst : 0 < box.firstCutoff) (hk₁ : box.firstCutoff ≤ k) (hs : 0 ≤ s)
    (hs₂ : s ≤ (box.lastHeight:ℝ)/2) (hrsq : r^2 = s^2+π^2)
    (hi : box.isolated = true) :
    ((1+4/(k:ℝ))*r)^2 ≤ s^2+9*π^2 := by
  let c : ℝ := (piLower:ℝ)
  let v : ℝ := (box.lastHeight:ℝ)/2
  have hc : 0 < c := by norm_num [c,piLower]
  have hcs : c ≤ π := pi_enclosure.1
  have hv : 0 ≤ v := hs.trans hs₂
  have kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk' : (box.firstCutoff:ℝ) ≤ k := by exact_mod_cast hk₁
  have hkpos' : (0:ℝ) < box.firstCutoff := by exact_mod_cast hfirst
  have hA : (1+4/(k:ℝ))^2 ≤ (1+4/(box.firstCutoff:ℝ))^2 := by
    have hd : 4/(k:ℝ) ≤ 4/(box.firstCutoff:ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hkpos' hk'
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right hd 1) 2
  have hB : (1+4/(box.firstCutoff:ℝ))^2 <
      1+8*c^2/(v^2+c^2) := by
    unfold ScalarBox.isolated quotientIsolated at hi
    simp only [decide_eq_true_eq] at hi
    have h : (((1+4/(box.firstCutoff:Rat))^2:Rat):ℝ) <
        ((1+8*piLower^2/((box.lastHeight:Rat)^2/4+piLower^2):Rat):ℝ) := by
      exact_mod_cast hi
    push_cast at h
    dsimp only [c,v]
    rw [div_pow]
    norm_num
    exact h
  have hC : c^2/(v^2+c^2) ≤ π^2/(s^2+π^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm : s*c ≤ v*π := mul_le_mul hs₂ hcs hc.le hv
    have h := pow_le_pow_left₀ (mul_nonneg hs hc.le) hm 2
    rw [mul_pow,mul_pow] at h
    calc
      _ = s^2*c^2 + c^2*π^2 := by ring
      _ ≤ v^2*π^2 + c^2*π^2 := add_le_add_left h _
      _ = _ := by ring
  rw [mul_pow,hrsq]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < s^2+π^2)).1
  calc
    _ ≤ _ := hA
    _ ≤ 1+8*c^2/(v^2+c^2) := hB.le
    _ ≤ 1+8*π^2/(s^2+π^2) := by
      rw [mul_div_assoc,mul_div_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hC (by norm_num)) _
    _ = _ := by field_simp; ring

private theorem prefactor_comparison {box : ScalarBox} {k : ℕ} {r δ : ℝ}
    (hk : 8 ≤ k) (hL : k ≤ box.lastCutoff) (hr : 0 < r)
    (hrU : r ≤ fixedValue box.radius) (hδ : 0 < δ)
    (hchoice : δ = if box.isolated then min (1/2) (r/(k:ℝ))
      else min (1/2) (min ((3/100)*r/(k:ℝ)) (π^2/r))) :
    2*r/((π/r)*δ) ≤ (box.prefactorUpper:ℝ) := by
  let c : ℝ := (piLower:ℝ)
  let A : ℝ := fixedValue box.radius
  let L : ℝ := box.lastCutoff
  have hc : 0 < c := by norm_num [c,piLower]
  have hcs : c ≤ π := pi_enclosure.1
  have hA : r ≤ A := hrU
  have hk' : (k:ℝ) ≤ L := by dsimp only [L]; exact_mod_cast hL
  have hL' : 0 ≤ L := by positivity
  have hA₀ := hr.le.trans hA
  have kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h4 : 4*r^2/π ≤ 4*A^2/c := by
    refine div_le_div₀ (show 0 ≤ 4*A^2 by positivity) ?_ hc hcs
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hA 2) (by norm_num)
  have h2 : 2*(k:ℝ)*r/π ≤ 2*L*A/c := by
    refine div_le_div₀ (show 0 ≤ 2*L*A by positivity) ?_ hc hcs
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (mul_le_mul hk' hA hr.le hL') (by norm_num : (0:ℝ) ≤ 2)
  have h200 : (200/3)*(k:ℝ)*r/π ≤ (200/3)*L*A/c := by
    refine div_le_div₀ (show 0 ≤ (200/3)*L*A by positivity) ?_ hc hcs
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (mul_le_mul hk' hA hr.le hL') (by norm_num : (0:ℝ) ≤ 200/3)
  have hcube : 2*r^3/π^3 ≤ 2*A^3/c^3 := by
    apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hc.le hcs _)
    gcongr
  have he : 2*r/((π/r)*δ) = 2*r^2/(π*δ) := by field_simp
  rw [he]
  by_cases hi : box.isolated = true
  · have hp : (box.prefactorUpper:ℝ) = max (4*A^2/c) (2*L*A/c) := by
      simp only [ScalarBox.prefactorUpper,prefactor,hi,if_true]
      push_cast
      rfl
    rw [hp]
    by_cases hg : (1/2:ℝ) ≤ r/(k:ℝ)
    · rw [show δ=1/2 by simpa only [hi,if_true,min_eq_left hg] using hchoice]
      calc
        _ = 4*r^2/π := by ring
        _ ≤ _ := h4.trans (le_max_left _ _)
    · rw [show δ=r/(k:ℝ) by simpa only [hi,if_true,min_eq_right (le_of_not_ge hg)] using hchoice]
      calc
        _ = 2*(k:ℝ)*r/π := by field_simp
        _ ≤ _ := h2.trans (le_max_right _ _)
  · have hf : box.isolated = false := Bool.eq_false_iff.mpr hi
    have hp : (box.prefactorUpper:ℝ) = max (max (4*A^2/c) ((200/3)*L*A/c)) (2*A^3/c^3) := by
      simp only [ScalarBox.prefactorUpper,prefactor,hf]
      push_cast
      rfl
    rw [hp]
    by_cases hg : (1/2:ℝ) ≤ min ((3/100)*r/(k:ℝ)) (π^2/r)
    · rw [show δ=1/2 by simpa only [hf,Bool.false_eq_true,if_false,min_eq_left hg] using hchoice]
      calc
        _ = 4*r^2/π := by ring
        _ ≤ _ := h4.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hh : δ = min ((3/100)*r/(k:ℝ)) (π^2/r) := by
        simpa only [hf,Bool.false_eq_true,if_false,min_eq_right (le_of_not_ge hg)] using hchoice
      by_cases hdist : (3/100)*r/(k:ℝ) ≤ π^2/r
      · rw [hh,min_eq_left hdist]
        calc
          _ = (200/3)*(k:ℝ)*r/π := by field_simp; ring
          _ ≤ _ := h200.trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [hh,min_eq_right (le_of_not_ge hdist)]
        calc
          _ = 2*r^3/π^3 := by field_simp
          _ ≤ _ := hcube.trans (le_max_right _ _)

/-- A checked scalar prefactor and a continuous logarithmic cost give the
same regular-circle bound for any analytic numerator budget. -/
theorem ScalarBox.twoCircleBudgetAt_of_log_bound {box : ScalarBox}
    {sizeFloor aspect prefactorDivisor : ℕ} {margin : ℚ} {M L : ℝ}
    (hfirst : 0 < box.firstCutoff) (hdivisor : 0 < prefactorDivisor)
    (hprefix : box.prefactorUpper / prefactorDivisor ≤ expTaylorLower (1/8)^box.tick)
    (hamp : M ≤ L)
    (hcost : (box.tick:ℝ)/8+L-box.penaltyLowerAt sizeFloor aspect < -(margin:ℝ))
    {n k : ℕ} {s r : ℝ}
    (hk : 8 ≤ k) (hk₁ : box.firstCutoff ≤ k) (hk₂ : k ≤ box.lastCutoff)
    (hn : sizeFloor ≤ n) (haspect : aspect*k ≤ n)
    (hs : 0 ≤ s) (hs₁ : (box.firstHeight:ℝ)/2 ≤ s) (hs₂ : s ≤ (box.lastHeight:ℝ)/2)
    (hr : 0 < r) (hrsq : r^2 = s^2+π^2) (hphase : 1 ≤ (n:ℝ)*(π/r)^2)
    (hrU : r ≤ fixedValue box.radius) :
    TwoCircleBudgetAt n k prefactorDivisor s r M margin := by
  have kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let g : ℝ := (gain box.isolated:ℝ)
  have gpos : 0 < g := by
    unfold g gain
    split <;> norm_num
  let δ := if box.isolated then min (1/2) (r/(k:ℝ))
    else min (1/2) (min ((3/100)*r/(k:ℝ)) (π^2/r))
  have hδ : 0 < δ := by dsimp only [δ]; split <;> exact lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1/2 := by dsimp only [δ]; split <;> exact min_le_left _ _
  obtain ⟨R,hlo,hhi,hgap⟩ : ∃ R : ℝ, (1+g/(k:ℝ))*r ≤ R ∧ R ≤ (1+3/(k:ℝ))*r ∧
      ∀ w : ℂ, ‖w‖=R → ∀ l : ℤ, δ ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖ := by
    have hkR : (8:ℝ) ≤ k := by exact_mod_cast hk
    by_cases hi : box.isolated = true
    · have hg : g=3 := by norm_num [g,gain,hi]
      refine ⟨(1+3/(k:ℝ))*r,by rw [hg],le_rfl,?_⟩
      intro w hw l
      have h := intermediate_isolated_circle_gap hkR hr hrsq
        (isolated_above hk hfirst hk₁ hs hs₂ hrsq hi) w hw l
      exact (show δ ≤ r/(k:ℝ) by simpa only [δ,hi,if_true] using min_le_right (1/2:ℝ) (r/(k:ℝ))).trans h
    · have hh : box.isolated = false := Bool.eq_false_iff.mpr hi
      have hg : g=14/5 := by norm_num [g,gain,hh]
      obtain ⟨R,hlo,hhi,hgap⟩ := intermediate_two_circle_gap hkR hr hrsq
      refine ⟨R,by rwa [hg],hhi,?_⟩
      intro w hw l
      exact (show δ ≤ min ((3/100)*r/(k:ℝ)) (π^2/r) by
        simp only [δ,hh,Bool.false_eq_true,if_false]; exact min_le_right _ _).trans (hgap w hw l)
  have hR : r < R := by
    apply lt_of_lt_of_le _ hlo
    have := div_pos gpos kpos
    nlinarith only [mul_pos this hr]
  have hR₀ : 0 < R := hr.trans hR
  have pref := prefactor_comparison hk hk₂ hr hrU hδ (rfl : δ = _)
  have hdR : (0:ℝ) < prefactorDivisor := Nat.cast_pos.mpr hdivisor
  have prefpos : 0 < (2*r/((π/r)*δ))/(prefactorDivisor:ℝ) := by positivity
  have hpRef : (2*r/((π/r)*δ))/(prefactorDivisor:ℝ) ≤
      ((box.prefactorUpper / prefactorDivisor : ℚ):ℝ) := by
    push_cast
    exact div_le_div_of_nonneg_right pref hdR.le
  have hpQ : 0 < box.prefactorUpper / prefactorDivisor := by exact_mod_cast prefpos.trans_le hpRef
  have hpLog := (Real.log_le_log prefpos hpRef).trans (prefactor_log_upper hpQ hprefix)
  have hpen := radius_penalty hk hk₁ hk₂ hn haspect hs hs₁ hr hrsq hphase hlo
  refine ⟨R,δ,hR,hhi,hδ,hδhalf,hgap,?_⟩
  apply (Real.log_lt_iff_lt_exp (by positivity)).mp
  rw [Real.log_div hR₀.ne' hr.ne'] at hpen
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow,Real.log_div hr.ne' hR₀.ne']
  linarith only [hpLog,hamp,hpen,hcost]

/-- Interpret one accepted coefficient and scalar budget on its continuous
height interval and over its full cutoff group. -/
theorem ScalarBox.twoCircleBudgetAt {box : ScalarBox} {costs factors : List ℕ}
    {sizeFloor aspect prefactorDivisor : ℕ} {margin : ℚ}
    (hbox : box.acceptsAt sizeFloor aspect prefactorDivisor margin costs factors = true)
    (hdivisor : 0 < prefactorDivisor)
    (hweights : factorsValid box.firstCutoff factors = true)
    {n k : ℕ} {s r : ℝ} (c : ℕ → ℝ)
    (hk : 8 ≤ k) (hk₁ : box.firstCutoff ≤ k) (hk₂ : k ≤ box.lastCutoff)
    (hn : sizeFloor ≤ n) (haspect : aspect*k ≤ n)
    (hs : 0 ≤ s) (hs₁ : (box.firstHeight:ℝ)/2 ≤ s) (hs₂ : s ≤ (box.lastHeight:ℝ)/2)
    (hr : 0 < r) (hrsq : r^2 = s^2+π^2) (hphase : 1 ≤ (n:ℝ)*(π/r)^2)
    (hrU : r ≤ fixedValue box.radius)
    (hc : k-1 ≤ costs.length) (hf : k-1 ≤ factors.length)
    (hcoeff : ∀ j < k-1, 0 ≤ c (j+1) ∧ c (j+1) ≤ fixedValue (costs[j]?.getD 0)) :
    TwoCircleBudgetAt n k prefactorDivisor s r (radialAmplitudeCost k c) margin := by
  have hfirst : 0 < box.firstCutoff := by
    have hw := hweights
    simp only [factorsValid,Bool.and_eq_true,decide_eq_true_eq] at hw
    exact hw.1
  have hamp : radialAmplitudeCost k c ≤ (weightedSum costs factors:ℝ)/(scale:ℝ)^2 := by
    apply weightedSum_upper hc hf _ _ hcoeff
    intro j hj
    exact ⟨by positivity,factors_upper hweights hk₁ (hj.trans_le hf)⟩
  have hcost : (box.tick:ℝ)/8 + (weightedSum costs factors:ℝ)/(scale:ℝ)^2-
      box.penaltyLowerAt sizeFloor aspect < -(margin:ℝ) := by
    have hh := (Rat.cast_lt (K:=ℝ)).mpr (scalarBoundsAt hbox).2
    simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_pow,
      Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg] using hh
  exact ScalarBox.twoCircleBudgetAt_of_log_bound hfirst hdivisor (scalarBoundsAt hbox).1 hamp
    hcost hk hk₁ hk₂ hn haspect hs hs₁ hs₂ hr hrsq hphase hrU

/-- Interpret one accepted coefficient and scalar budget on its continuous
height interval and over its full cutoff group. -/
theorem ScalarBox.twoCircleBudget {box : ScalarBox} {costs factors : List ℕ}
    (hbox : box.accepts costs factors = true)
    (hweights : factorsValid box.firstCutoff factors = true)
    {n k : ℕ} {s r : ℝ} (c : ℕ → ℝ)
    (hk : 8 ≤ k) (hk₁ : box.firstCutoff ≤ k) (hk₂ : k ≤ box.lastCutoff)
    (hn : 251 ≤ n) (haspect : 20*k ≤ n)
    (hs : 0 ≤ s) (hs₁ : (box.firstHeight:ℝ)/2 ≤ s) (hs₂ : s ≤ (box.lastHeight:ℝ)/2)
    (hr : 0 < r) (hrsq : r^2 = s^2+π^2) (hphase : 1 ≤ (n:ℝ)*(π/r)^2)
    (hrU : r ≤ fixedValue box.radius)
    (hc : k-1 ≤ costs.length) (hf : k-1 ≤ factors.length)
    (hcoeff : ∀ j < k-1, 0 ≤ c (j+1) ∧ c (j+1) ≤ fixedValue (costs[j]?.getD 0)) :
    TwoCircleBudget n k s r (radialAmplitudeCost k c) := by
  simpa only [TwoCircleBudgetAt,TwoCircleBudget,Rat.cast_ofNat,Nat.cast_one,div_one] using
    ScalarBox.twoCircleBudgetAt (ScalarBox.acceptsAt_of_legacy hbox) (by decide) hweights c hk hk₁ hk₂
      hn haspect hs hs₁ hs₂ hr hrsq hphase hrU hc hf hcoeff

#print axioms ScalarBox.twoCircleBudgetAt_of_log_bound
#print axioms ScalarBox.twoCircleBudgetAt
#print axioms ScalarBox.twoCircleBudget
end OpenMathResearch.LongCycleExcedances.RationalAmplitude

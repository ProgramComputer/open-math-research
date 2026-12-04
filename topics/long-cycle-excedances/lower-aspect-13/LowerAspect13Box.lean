import LowerAspect13Trace
import RationalAmplitudeSelection

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude
open Finset Real
open RepositoryQuotientAudit

private def lowerBoxGain (box : ScalarBox) : ℚ := 1+3/box.firstCutoff
private def lowerBoxRadius (box : ScalarBox) : ℚ := (box.radius:ℚ)/scale
private def lowerBoxFirstMinor (box : ScalarBox) : ℚ :=
  (sqrtRoundUp (ratioArgument box.lastHeight 1):ℚ)/scale

private def lowerHarmonicPrefixRat (k : ℕ) : ℚ :=
  ∑ j ∈ range (k-2), 1/((j+2:ℕ):ℚ)

private def boxHarmonicUpper (loss : ℚ) (box : ScalarBox) (c₁ : ℕ) : ℚ :=
  let A := lowerBoxGain box
  let Q := lowerBoxFirstMinor box
  let R := lowerBoxRadius box
  2*(1/2+loss)+lowerHarmonicPrefixRat box.lastCutoff+
    min (lowerHarmonicPrefixRat box.lastCutoff) (R/(2*piLower))+A*((c₁:ℚ)/scale)+
    (R/piLower)^2/4*(A^2/(1-A*Q)+1/(1-Q))

/-- Use the validated coefficient vector or the principal-pole estimate,
whichever gives a smaller upper bound on this rectangle. -/
def contourBoxAmplitude (loss : ℚ) (box : ScalarBox) (c₁ : ℕ) (costs factors : List ℕ) : ℚ :=
  let full := (weightedSum costs factors:ℚ)/(scale:ℚ)^2
  if lowerBoxGain box*lowerBoxFirstMinor box < 1 then
    min full (boxHarmonicUpper loss box c₁)
  else full

def contourBoxChecksAt (margin : ℚ) (sizeFloor aspect : ℕ) (loss : ℚ)
    (box : ScalarBox) (c₁ : ℕ) (costs factors : List ℕ) : Bool :=
  decide (box.prefactorUpper/2 ≤ expTaylorLower (1/8)^box.tick) &&
  decide ((box.tick:ℚ)/8+contourBoxAmplitude loss box c₁ costs factors-
    box.penaltyLowerAt sizeFloor aspect < -margin)

abbrev contourBoxChecks := contourBoxChecksAt (13/8)

abbrev lowerBoxAmplitude := contourBoxAmplitude 9
abbrev lowerBoxChecks := contourBoxChecks 251 13 9

private theorem geom_prefix_le {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) (m : ℕ) :
    (∑ j ∈ range m, x^j) ≤ 1/(1-x) := by
  rw [one_div,←tsum_geometric_of_lt_one h₀ h₁]
  exact (summable_geometric_of_lt_one h₀ h₁).sum_le_tsum _ (fun j _ => pow_nonneg h₀ j)

private theorem nonprincipal_log_cost_le_geom {k : ℕ} {s A Q R : ℝ}
    (hA : 1+3/(k:ℝ) ≤ A) (hr : numeratorRadius s ≤ R) (hQ : 0 ≤ Q)
    (hminor : normalizedOddRadius s 1 ≤ Q) (hgeo : A*Q < 1) :
    (∑ j ∈ range (k-2), ‖nonprincipalLogSeries s (j+2)‖*((1+3/(k:ℝ))^(j+2)+1)) ≤
      (R/(piLower:ℝ))^2/4*(A^2/(1-A*Q)+1/(1-Q)) := by
  let X : ℝ := (R/(piLower:ℝ))^2/4
  have hr₀ : 0 ≤ R := (numeratorRadius_pos s).le.trans hr
  have hc : 0 < (piLower:ℝ) := by norm_num [piLower]
  have hA₁ : 1 ≤ A := (le_add_of_nonneg_right (by positivity : 0 ≤ 3/(k:ℝ))).trans hA
  have hA₀ := zero_le_one.trans hA₁
  have hq : Q < 1 := (le_mul_of_one_le_left hQ hA₁).trans_lt hgeo
  have hR : (numeratorRadius s/π)^2 ≤ (R/(piLower:ℝ))^2 := by
    apply pow_le_pow_left₀ (div_nonneg (numeratorRadius_pos s).le pi_pos.le)
    exact div_le_div₀ hr₀ hr hc pi_enclosure.1
  have hcoeff (j : ℕ) : ‖nonprincipalLogSeries s (j+2)‖ ≤ X*Q^j := by
    have hb := nonprincipal_log_series_bound s (show 2 ≤ j+2 by omega)
    have hj : (2:ℝ) ≤ ((j+2:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ j+2 by omega)
    have hrj : (numeratorRadius s/π)^2/(2*((j+2:ℕ):ℝ)) ≤ X := by
      exact div_le_div₀ (sq_nonneg _) hR (by norm_num) (by linarith only [hj])
    have hm : 0 ≤ normalizedOddRadius s 1 := by
      exact div_nonneg (numeratorRadius_pos s).le (norm_nonneg _)
    rw [Nat.add_sub_cancel] at hb
    exact hb.trans (mul_le_mul hrj (pow_le_pow_left₀ hm hminor _) (by positivity) (by positivity))
  calc
    _ ≤ ∑ j ∈ range (k-2), X*(A^2*(A*Q)^j+Q^j) := by
      apply sum_le_sum
      intro j _
      have hpow := pow_le_pow_left₀ (show 0 ≤ 1+3/(k:ℝ) by positivity) hA (j+2)
      refine (mul_le_mul (hcoeff j) (add_le_add hpow (le_refl 1)) (by positivity) (by positivity)).trans_eq ?_
      rw [pow_add A,mul_pow]
      ring
    _ = X*(A^2*(∑ j ∈ range (k-2), (A*Q)^j)+∑ j ∈ range (k-2), Q^j) := by
      rw [←mul_sum,sum_add_distrib,←mul_sum]
    _ ≤ X*(A^2*(1/(1-A*Q))+1/(1-Q)) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (geom_prefix_le (mul_nonneg hA₀ hQ) hgeo _) (sq_nonneg A))
        (geom_prefix_le hQ hq _)) (by positivity)
    _ = _ := by dsimp only [X]; ring

private theorem contour_box_log_bound {loss : ℚ} {box : ScalarBox} {k c₁ : ℕ} {s : ℝ}
    {costs factors : List ℕ} (hfirst : 0 < box.firstCutoff)
    (hk₁ : box.firstCutoff ≤ k) (hk₂ : k ≤ box.lastCutoff)
    (hs : 0 ≤ s) (hv : s ≤ (box.lastHeight:ℝ)/2)
    (hr : numeratorRadius s ≤ fixedValue box.radius)
    (hfactors : factorsValid box.firstCutoff factors = true)
    (hc : k-1 ≤ costs.length) (hf : k-1 ≤ factors.length)
    (hvector : ∀ j < k-1, ‖numeratorLogSeries s (j+1)‖ ≤ fixedValue (costs[j]?.getD 0))
    (hlin : ‖numeratorLogSeries s 1‖ ≤ fixedValue c₁) :
    contourLogCost (loss:ℝ) k s ≤ (contourBoxAmplitude loss box c₁ costs factors:ℝ) := by
  have hfull : radialAmplitudeCost k (fun j => ‖numeratorLogSeries s j‖) ≤
      (weightedSum costs factors:ℝ)/(scale:ℝ)^2 := by
    apply weightedSum_upper hc hf _ _ (fun j hj => ⟨norm_nonneg _,hvector j hj⟩)
    intro j hj
    exact ⟨by positivity,factors_upper hfactors hk₁ (hj.trans_le hf)⟩
  let A := (lowerBoxGain box:ℝ)
  let Q := (lowerBoxFirstMinor box:ℝ)
  let R := (lowerBoxRadius box:ℝ)
  unfold contourBoxAmplitude contourLogCost
  split_ifs with hgeo
  · rw [Rat.cast_min]
    apply le_min
    · push_cast
      exact (min_le_left _ _).trans hfull
    · apply (min_le_right _ _).trans
      have hA : 1+3/(k:ℝ) ≤ A := by
        dsimp only [A,lowerBoxGain]
        push_cast
        have hfirst' : (0:ℝ) < box.firstCutoff := Nat.cast_pos.mpr hfirst
        exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hfirst' (by exact_mod_cast hk₁))
      have hR : numeratorRadius s ≤ R := by
        dsimp only [R,lowerBoxRadius]
        push_cast
        exact hr
      have hm : normalizedOddRadius s 1 ≤ Q := by
        dsimp only [Q,lowerBoxFirstMinor]
        push_cast
        exact (normalizedOddRadius_box hs hv (by norm_num [piLower]) pi_enclosure.1 1).trans
          (ratioArgument_upper box.lastHeight 1)
      have hQ : 0 ≤ Q := by dsimp only [Q,lowerBoxFirstMinor]; push_cast; positivity
      have hgeoR : A*Q < 1 := by
        have h := (Rat.cast_lt (K:=ℝ)).mpr hgeo
        push_cast at h
        exact h
      have htail := nonprincipal_log_cost_le_geom hA hR hQ hm hgeoR
      have hH : lowerHarmonicPrefix k ≤ (lowerHarmonicPrefixRat box.lastCutoff:ℝ) := by
        unfold lowerHarmonicPrefix lowerHarmonicPrefixRat
        push_cast
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
      have hline : (1+3/(k:ℝ))*‖numeratorLogSeries s 1‖ ≤ A*fixedValue c₁ :=
        mul_le_mul hA hlin (norm_nonneg _) (by linarith only [hA,show (0:ℝ)≤1+3/(k:ℝ) by positivity])
      have hratio : numeratorRadius s/(2*π) ≤ R/(2*(piLower:ℝ)) :=
        div_le_div₀ ((numeratorRadius_pos s).le.trans hR) hR (by norm_num [piLower])
          (mul_le_mul_of_nonneg_left pi_enclosure.1 (by norm_num))
      have hcomp := min_le_min hH hratio
      unfold harmonicLogCost boxHarmonicUpper
      push_cast
      change _ ≤ 2*(1/2+(loss:ℝ)) + (lowerHarmonicPrefixRat box.lastCutoff:ℝ)+
        min (lowerHarmonicPrefixRat box.lastCutoff:ℝ) (R/(2*(piLower:ℝ)))+A*fixedValue c₁+
        (R/(piLower:ℝ))^2/4*(A^2/(1-A*Q)+1/(1-Q))
      linarith only [hH,hcomp,hline,htail]
  · push_cast
    exact (min_le_left _ _).trans hfull

/-- One certified height and cutoff rectangle supplies the original
real-part radial budget. -/
theorem contour_box_leaf_at {margin : ℚ} {sizeFloor aspect : ℕ} {loss : ℚ} {box : ScalarBox} {c₁ : ℕ} {q qHalf : UpDyadic}
    {inputs : HeightInputs} {state : HeightState} {costs factors : List ℕ}
    (hlayout : box.radius = inputs.radius)
    (hvalid : inputs.initialValid box.firstHeight box.lastHeight c₁ q qHalf state = true)
    (htrace : HeightTrace inputs 2 state costs)
    (hweights : factorsValid box.firstCutoff factors = true)
    (hcheck : contourBoxChecksAt margin sizeFloor aspect loss box c₁ (c₁::costs) factors = true)
    {n k : ℕ} {s : ℝ} (hk : 13 ≤ k) (hK : k ≤ 499)
    (hk₁ : box.firstCutoff ≤ k) (hk₂ : k ≤ box.lastCutoff)
    (hn : sizeFloor ≤ n) (ha : aspect*k ≤ n) (hs : 0 ≤ s)
    (hlo : (box.firstHeight:ℝ)/2 ≤ s) (hhi : s ≤ (box.lastHeight:ℝ)/2)
    (hphase : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2)
    (hcount : box.lastCutoff-1 ≤ (c₁::costs).length)
    (hfactors : box.lastCutoff-1 ≤ factors.length)
    (hfrequency : AllFrequencies) :
    TwoCircleBudgetAt n k 2 s (numeratorRadius s) (contourLogCost (loss:ℝ) k s) (margin:ℝ) := by
  obtain ⟨hru,hcoef⟩ := actualHeightCoefficients hvalid htrace (by omega) hs hlo hhi
    (hfrequency s box.firstHeight k hK hlo)
  rw [←hlayout] at hru
  have hfirst : 0 < box.firstCutoff := by
    have h := hweights
    simp only [factorsValid,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  have hcs : k-1 ≤ (c₁::costs).length := by omega
  have hfs : k-1 ≤ factors.length := by omega
  have hv (j : ℕ) (hj : j < k-1) :
      ‖numeratorLogSeries s (j+1)‖ ≤ fixedValue ((c₁::costs)[j]?.getD 0) :=
    hcoef j (hj.trans_le hcs) (by omega)
  have h₁ : ‖numeratorLogSeries s 1‖ ≤ fixedValue c₁ := by simpa using hv 0 (by omega)
  have hlog := contour_box_log_bound (loss:=loss) hfirst hk₁ hk₂ hs hhi hru hweights hcs hfs hv h₁
  simp only [contourBoxChecksAt,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  have hcost : (box.tick:ℝ)/8+(contourBoxAmplitude loss box c₁ (c₁::costs) factors:ℝ)-
      box.penaltyLowerAt sizeFloor aspect < -(margin:ℝ) := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr hcheck.2
    push_cast at h ⊢
    exact h
  have h := ScalarBox.twoCircleBudgetAt_of_log_bound hfirst (by decide) hcheck.1 hlog hcost
    (by omega) hk₁ hk₂ hn ha hs hlo hhi (numeratorRadius_pos s) (sq_sqrt (by positivity)) hphase hru
  exact h

theorem contour_box_leaf {sizeFloor aspect : ℕ} {loss : ℚ} {box : ScalarBox} {c₁ : ℕ} {q qHalf : UpDyadic}
    {inputs : HeightInputs} {state : HeightState} {costs factors : List ℕ}
    (hlayout : box.radius = inputs.radius)
    (hvalid : inputs.initialValid box.firstHeight box.lastHeight c₁ q qHalf state = true)
    (htrace : HeightTrace inputs 2 state costs)
    (hweights : factorsValid box.firstCutoff factors = true)
    (hcheck : contourBoxChecks sizeFloor aspect loss box c₁ (c₁::costs) factors = true)
    {n k : ℕ} {s : ℝ} (hk : 13 ≤ k) (hK : k ≤ 499)
    (hk₁ : box.firstCutoff ≤ k) (hk₂ : k ≤ box.lastCutoff)
    (hn : sizeFloor ≤ n) (ha : aspect*k ≤ n) (hs : 0 ≤ s)
    (hlo : (box.firstHeight:ℝ)/2 ≤ s) (hhi : s ≤ (box.lastHeight:ℝ)/2)
    (hphase : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2)
    (hcount : box.lastCutoff-1 ≤ (c₁::costs).length)
    (hfactors : box.lastCutoff-1 ≤ factors.length)
    (hfrequency : AllFrequencies) :
    TwoCircleBudgetAt n k 2 s (numeratorRadius s) (contourLogCost (loss:ℝ) k s) (13/8) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using
    contour_box_leaf_at hlayout hvalid htrace hweights hcheck hk hK hk₁ hk₂ hn ha hs hlo hhi
      hphase hcount hfactors hfrequency

theorem lower_aspect13_leaf {box : ScalarBox} {c₁ : ℕ} {q qHalf : UpDyadic}
    {inputs : HeightInputs} {state : HeightState} {costs factors : List ℕ}
    (hlayout : box.radius = inputs.radius)
    (hvalid : inputs.initialValid box.firstHeight box.lastHeight c₁ q qHalf state = true)
    (htrace : HeightTrace inputs 2 state costs)
    (hweights : factorsValid box.firstCutoff factors = true)
    (hcheck : lowerBoxChecks box c₁ (c₁::costs) factors = true)
    {n k : ℕ} {s : ℝ} (hk : 13 ≤ k) (hK : k ≤ 76)
    (hk₁ : box.firstCutoff ≤ k) (hk₂ : k ≤ box.lastCutoff)
    (hn : 251 ≤ n) (ha : 13*k ≤ n) (hs : 0 ≤ s)
    (hlo : (box.firstHeight:ℝ)/2 ≤ s) (hhi : s ≤ (box.lastHeight:ℝ)/2)
    (hphase : 1 ≤ (n:ℝ)*(π/numeratorRadius s)^2)
    (hcount : box.lastCutoff-1 ≤ (c₁::costs).length)
    (hfactors : box.lastCutoff-1 ≤ factors.length)
    (hfrequency : AllFrequencies) :
    TwoCircleBudgetAt n k 2 s (numeratorRadius s) (lowerAspect13LogCost k s) (13/8) := by
  have h := contour_box_leaf hlayout hvalid htrace hweights hcheck
    hk (by omega) hk₁ hk₂ hn ha hs hlo hhi hphase hcount hfactors hfrequency
  simpa only [Rat.cast_ofNat] using h

/-- A lower-size rectangle in the cutoff and twice the contour height. -/
def LowerBoxBudget (a b lo hi : ℕ) : Prop :=
  ∀ {n k : ℕ} {s : ℝ}, 13 ≤ k → k ≤ 76 → a ≤ k → k ≤ b →
    251 ≤ n → 13*k ≤ n → 0 ≤ s → (lo:ℝ)/2 ≤ s → s ≤ (hi:ℝ)/2 →
    1 ≤ (n:ℝ)*(π/numeratorRadius s)^2 →
    TwoCircleBudgetAt n k 2 s (numeratorRadius s) (lowerAspect13LogCost k s) (13/8)

theorem lower_box_split_cutoff {a b m lo hi : ℕ}
    (left : LowerBoxBudget a m lo hi) (right : LowerBoxBudget (m+1) b lo hi) :
    LowerBoxBudget a b lo hi := by
  intro n k s hk hK ha hb hn haspect hs hLo hHi hp
  by_cases hm : k ≤ m
  · exact left hk hK ha hm hn haspect hs hLo hHi hp
  · exact right hk hK (by omega) hb hn haspect hs hLo hHi hp

theorem lower_box_split_height {a b lo hi m : ℕ}
    (left : LowerBoxBudget a b lo m) (right : LowerBoxBudget a b m hi) :
    LowerBoxBudget a b lo hi := by
  intro n k s hk hK ha hb hn haspect hs hLo hHi hp
  by_cases hm : s ≤ (m:ℝ)/2
  · exact left hk hK ha hb hn haspect hs hLo hm hp
  · exact right hk hK ha hb hn haspect hs (le_of_not_ge hm) hHi hp

/-- A certified rectangle in the cutoff and twice the contour height. -/
def ContourBoxBudget (sizeFloor aspect : ℕ) (loss : ℚ) (a b lo hi : ℕ) : Prop :=
  ∀ {n k : ℕ} {s : ℝ}, 13 ≤ k → a ≤ k → k ≤ b →
    sizeFloor ≤ n → aspect*k ≤ n → 0 ≤ s → (lo:ℝ)/2 ≤ s → s ≤ (hi:ℝ)/2 →
    1 ≤ (n:ℝ)*(π/numeratorRadius s)^2 →
    TwoCircleBudgetAt n k 2 s (numeratorRadius s) (contourLogCost (loss:ℝ) k s) (13/8)

theorem contour_box_split_cutoff {sizeFloor aspect : ℕ} {loss : ℚ} {a b m lo hi : ℕ}
    (left : ContourBoxBudget sizeFloor aspect loss a m lo hi)
    (right : ContourBoxBudget sizeFloor aspect loss (m+1) b lo hi) :
    ContourBoxBudget sizeFloor aspect loss a b lo hi := by
  intro n k s hk ha hb hn haspect hs hLo hHi hp
  by_cases hm : k ≤ m
  · exact left hk ha hm hn haspect hs hLo hHi hp
  · exact right hk (by omega) hb hn haspect hs hLo hHi hp

theorem contour_box_split_height {sizeFloor aspect : ℕ} {loss : ℚ} {a b lo hi m : ℕ}
    (left : ContourBoxBudget sizeFloor aspect loss a b lo m)
    (right : ContourBoxBudget sizeFloor aspect loss a b m hi) :
    ContourBoxBudget sizeFloor aspect loss a b lo hi := by
  intro n k s hk ha hb hn haspect hs hLo hHi hp
  by_cases hm : s ≤ (m:ℝ)/2
  · exact left hk ha hb hn haspect hs hLo hm hp
  · exact right hk ha hb hn haspect hs (le_of_not_ge hm) hHi hp

#print axioms contour_box_leaf_at
#print axioms contour_box_leaf
#print axioms lower_aspect13_leaf
end OpenMathResearch.LongCycleExcedances.RationalAmplitude

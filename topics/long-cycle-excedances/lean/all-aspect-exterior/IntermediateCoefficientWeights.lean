import IntermediateRowAlgebra
import IntermediateCharges

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Polynomial

/-- Lower-side monomial weights relative to a positive old central
coefficient. The shifted expression has coefficient (j−h)α+δ. -/
theorem intermediate_left_weights_from_1000 (P Q : ℝ[X]) (n : ℕ) {h j : ℕ} (hh : 0<h)
    (hj : 0<j) (hjh : j<h) {u : ℝ} (hb : 0<windowAlpha P n h)
    (hx : 0 ≤ windowAlpha P n j/windowAlpha P n h)
    (hX : windowAlpha P n j/windowAlpha P n h ≤ (128/25)*(((h-j:ℕ):ℝ)+1))
    (hD : |windowDelta P Q n j/windowAlpha P n h| ≤ 72/100)
    (bare : (j:ℝ)^n/((17/20)*u)^(h-j) ≤ (h:ℝ)^n*(1/125)^(h-j)) :
    let W := frontCoefficientWeight h (17/20*u) (23/20*u) j
    |P.coeff j| * W ≤ P.coeff h*windowTail 11 6 1 (h-j) ∧
      |(Q-C (h:ℝ)*P).coeff j| * W ≤ P.coeff h*windowTail 13 24 2 (h-j) := by
  let b := windowAlpha P n h
  let x := windowAlpha P n j/b
  let D := windowDelta P Q n j/b
  let l := h-j
  let W := frontCoefficientWeight h (17/20*u) (23/20*u) j
  obtain ⟨p,s⟩ := window_coefficients_at_rank P Q n h hj hb
  change P.coeff j=((j:ℝ)^n*b)*x at p
  change (Q-C (h:ℝ)*P).coeff j=((j:ℝ)^n*b)*(((j:ℝ)-h)*x+D) at s
  have diff : (j:ℝ)-h=-(l:ℝ) := by dsimp [l]; rw [Nat.cast_sub hjh.le]; ring
  rw [diff] at s
  have hraw := window_alpha_scale P n hh
  change (h:ℝ)^n*b=P.coeff h at hraw
  have a0 : 0 ≤ P.coeff h := hraw ▸ mul_nonneg (by positivity) hb.le
  have scaled : ((j:ℝ)^n*b)*W ≤ P.coeff h*(1*(1/125)^l) := by
    dsimp only [W,frontCoefficientWeight]
    rw [if_neg (by omega : ¬h≤j),←hraw,one_mul]
    calc
      _ = ((j:ℝ)^n/((17/20)*u)^l)*b := by dsimp only [l]; ring
      _ ≤ ((h:ℝ)^n*(1/125)^l)*b := mul_le_mul_of_nonneg_right bare hb.le
      _ = _ := by ring
  have charges := intermediate_left_charges_from_1000 hx hX hD
  change (x*(1/125)^l ≤ _) ∧ (|-(l:ℝ)*x+D| * (1/125)^l ≤ _) at charges
  change 0 ≤ x at hx
  exact ⟨window_transport_bound p (by positivity) hb.le a0 scaled
      (by simpa only [one_mul,abs_of_nonneg hx] using charges.1) rfl,
    window_transport_bound s (by positivity) hb.le a0 scaled
      (by simpa only [one_mul] using charges.2) rfl⟩

theorem intermediate_left_weights_wider (P Q : ℝ[X]) (n : ℕ) {h j : ℕ} (hh : 0<h)
    (hj : 0<j) (hjh : j<h) {u : ℝ} (hb : 0<windowAlpha P n h)
    (hx : 0 ≤ windowAlpha P n j/windowAlpha P n h)
    (hX : windowAlpha P n j/windowAlpha P n h ≤ (128/25)*(((h-j:ℕ):ℝ)+1))
    (hD : |windowDelta P Q n j/windowAlpha P n h| ≤ 67/100)
    (bare : (j:ℝ)^n/((17/20)*u)^(h-j) ≤ (h:ℝ)^n*(1/125)^(h-j)) :
    let W := frontCoefficientWeight h (17/20*u) (23/20*u) j
    |P.coeff j| * W ≤ P.coeff h*windowTail 11 6 1 (h-j) ∧
      |(Q-C (h:ℝ)*P).coeff j| * W ≤ P.coeff h*windowTail 13 24 2 (h-j) :=
  intermediate_left_weights_from_1000 P Q n hh hj hjh hb hx hX (hD.trans (by norm_num)) bare

theorem intermediate_left_weights (P Q : ℝ[X]) (n : ℕ) {h j : ℕ} (hh : 0<h)
    (hj : 0<j) (hjh : j<h) {u : ℝ} (hb : 0<windowAlpha P n h)
    (hx : 0 ≤ windowAlpha P n j/windowAlpha P n h)
    (hX : windowAlpha P n j/windowAlpha P n h ≤ (128/25)*(((h-j:ℕ):ℝ)+1))
    (hD : |windowDelta P Q n j/windowAlpha P n h| ≤ 46/100)
    (bare : (j:ℝ)^n/((17/20)*u)^(h-j) ≤ (h:ℝ)^n*(1/125)^(h-j)) :
    let W := frontCoefficientWeight h (17/20*u) (23/20*u) j
    |P.coeff j| * W ≤ P.coeff h*windowTail 11 6 1 (h-j) ∧
      |(Q-C (h:ℝ)*P).coeff j| * W ≤ P.coeff h*windowTail 13 24 2 (h-j) :=
  intermediate_left_weights_wider P Q n hh hj hjh hb hx hX (hD.trans (by norm_num)) bare

/-- Beyond the upper center there is one extra power of the upper window
endpoint; its coefficient factor is exactly 23/20. -/
theorem intermediate_right_weights_from_1000 (P Q : ℝ[X]) (n : ℕ) {h j : ℕ}
    (hj : h+1<j) {u : ℝ} (hu : 0<u) (hb : 0<windowAlpha P n (h+1))
    (balance : u*P.coeff (h+1)=P.coeff h)
    (hx : 0 ≤ windowAlpha P n j/windowAlpha P n (h+1))
    (hX : windowAlpha P n j/windowAlpha P n (h+1) ≤ (128/25)*(((j-(h+1):ℕ):ℝ)+1))
    (hD : |windowDelta P Q n j/windowAlpha P n (h+1)| ≤ 15*((j-(h+1):ℕ):ℝ)*(((j-(h+1):ℕ):ℝ)+1))
    (first : j-(h+1)=1 → windowAlpha P n j/windowAlpha P n (h+1) ≤ 128/25 ∧
      |windowDelta P Q n j/windowAlpha P n (h+1)| ≤ 72/100)
    (bare : (j:ℝ)^n*((23/20)*u)^(j-(h+1)) ≤ ((h:ℝ)+1)^n*(1/125)^(j-(h+1))) :
    let W := frontCoefficientWeight h (17/20*u) (23/20*u) j
    |P.coeff j| * W ≤ P.coeff h*windowTail 6 6 1 (j-(h+1)) ∧
      |(Q-C (h:ℝ)*P).coeff j| * W ≤ P.coeff h*windowTail 13 24 2 (j-(h+1)) := by
  let b := windowAlpha P n (h+1)
  let x := windowAlpha P n j/b
  let D := windowDelta P Q n j/b
  let l := j-(h+1)
  let W := frontCoefficientWeight h (17/20*u) (23/20*u) j
  obtain ⟨p,s⟩ := window_coefficients_at_rank P Q n h (by omega : 0<j) hb
  change P.coeff j=((j:ℝ)^n*b)*x at p
  change (Q-C (h:ℝ)*P).coeff j=((j:ℝ)^n*b)*(((j:ℝ)-h)*x+D) at s
  have diff : (j:ℝ)-h=(l:ℝ)+1 := by
    dsimp only [l]; rw [Nat.cast_sub hj.le,Nat.cast_add,Nat.cast_one]; ring
  rw [diff] at s
  have hraw := window_alpha_scale P n (Nat.succ_pos h)
  change ((h+1:ℕ):ℝ)^n*b=P.coeff (h+1) at hraw
  push_cast at hraw
  have a0 : 0 ≤ P.coeff h := balance ▸ mul_nonneg hu.le (hraw ▸ mul_nonneg (by positivity) hb.le)
  have scaled : ((j:ℝ)^n*b)*W ≤ P.coeff h*((23/20)*(1/125)^l) := by
    dsimp only [W,frontCoefficientWeight]
    rw [if_pos (by omega : h≤j),show j-h=l+1 by dsimp [l]; omega,pow_succ]
    change (j:ℝ)^n*((23/20)*u)^l ≤ ((h:ℝ)+1)^n*(1/125)^l at bare
    have coeff := mul_le_mul_of_nonneg_right bare (show 0 ≤ b*((23/20)*u) by positivity)
    rw [←balance,←hraw]
    linarith only [coeff]
  have charges := intermediate_right_charges_from_1000 hx hX hD first
  change (((23/20)*x)*(1/125)^l ≤ _) ∧ (((23/20)*|((l:ℝ)+1)*x+D|)*(1/125)^l ≤ _) at charges
  change 0 ≤ x at hx
  exact ⟨window_transport_bound p (by positivity) hb.le a0 scaled
      (by simpa only [abs_of_nonneg hx] using charges.1) rfl,
    window_transport_bound s (by positivity) hb.le a0 scaled charges.2 rfl⟩

theorem intermediate_right_weights_wider (P Q : ℝ[X]) (n : ℕ) {h j : ℕ}
    (hj : h+1<j) {u : ℝ} (hu : 0<u) (hb : 0<windowAlpha P n (h+1))
    (balance : u*P.coeff (h+1)=P.coeff h)
    (hx : 0 ≤ windowAlpha P n j/windowAlpha P n (h+1))
    (hX : windowAlpha P n j/windowAlpha P n (h+1) ≤ (128/25)*(((j-(h+1):ℕ):ℝ)+1))
    (hD : |windowDelta P Q n j/windowAlpha P n (h+1)| ≤ 15*((j-(h+1):ℕ):ℝ)*(((j-(h+1):ℕ):ℝ)+1))
    (first : j-(h+1)=1 → windowAlpha P n j/windowAlpha P n (h+1) ≤ 128/25 ∧
      |windowDelta P Q n j/windowAlpha P n (h+1)| ≤ 67/100)
    (bare : (j:ℝ)^n*((23/20)*u)^(j-(h+1)) ≤ ((h:ℝ)+1)^n*(1/125)^(j-(h+1))) :
    let W := frontCoefficientWeight h (17/20*u) (23/20*u) j
    |P.coeff j| * W ≤ P.coeff h*windowTail 6 6 1 (j-(h+1)) ∧
      |(Q-C (h:ℝ)*P).coeff j| * W ≤ P.coeff h*windowTail 13 24 2 (j-(h+1)) :=
  intermediate_right_weights_from_1000 P Q n hj hu hb balance hx hX hD
    (fun e => ⟨(first e).1,(first e).2.trans (by norm_num)⟩) bare

theorem intermediate_right_weights (P Q : ℝ[X]) (n : ℕ) {h j : ℕ}
    (hj : h+1<j) {u : ℝ} (hu : 0<u) (hb : 0<windowAlpha P n (h+1))
    (balance : u*P.coeff (h+1)=P.coeff h)
    (hx : 0 ≤ windowAlpha P n j/windowAlpha P n (h+1))
    (hX : windowAlpha P n j/windowAlpha P n (h+1) ≤ (128/25)*(((j-(h+1):ℕ):ℝ)+1))
    (hD : |windowDelta P Q n j/windowAlpha P n (h+1)| ≤ 15*((j-(h+1):ℕ):ℝ)*(((j-(h+1):ℕ):ℝ)+1))
    (first : j-(h+1)=1 → windowAlpha P n j/windowAlpha P n (h+1) ≤ 128/25 ∧
      |windowDelta P Q n j/windowAlpha P n (h+1)| ≤ 46/100)
    (bare : (j:ℝ)^n*((23/20)*u)^(j-(h+1)) ≤ ((h:ℝ)+1)^n*(1/125)^(j-(h+1))) :
    let W := frontCoefficientWeight h (17/20*u) (23/20*u) j
    |P.coeff j| * W ≤ P.coeff h*windowTail 6 6 1 (j-(h+1)) ∧
      |(Q-C (h:ℝ)*P).coeff j| * W ≤ P.coeff h*windowTail 13 24 2 (j-(h+1)) :=
  intermediate_right_weights_wider P Q n hj hu hb balance hx hX hD
    (fun one => ⟨(first one).1,(first one).2.trans (by norm_num)⟩) bare

#print axioms intermediate_left_weights
#print axioms intermediate_right_weights
end OpenMathResearch.LongCycleExcedances

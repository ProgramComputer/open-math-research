import ActiveSignSlice
import LongCycleFinite.Rounded
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace OpenMathResearch.LongCycleExcedances.FiniteSigns
open Polynomial LongCycleFinite
open private mulDown mulUp from LongCycleFinite.Rounded

noncomputable def modulus (numerator bits : ℕ) : ℝ := (numerator:ℝ)/(2:ℝ)^bits

private theorem modulus_pos {numerator bits : ℕ} (h : 0 < numerator) : 0 < modulus numerator bits := by
  exact div_pos (by exact_mod_cast h) (by positivity)

private theorem leftShoulderOK_sound (row : List ℕ) (numerator bits first : ℕ) (hp : 0 < numerator)
    (h : leftShoulderOK row numerator bits first = true) :
    first<2 ∨ amplitude row (modulus numerator bits) (first-2) ≤ amplitude row (modulus numerator bits) (first-1) := by
  by_cases hs : first<2
  · exact Or.inl hs
  refine Or.inr ?_
  unfold leftShoulderOK at h
  have hRaw := (of_decide_eq_true h).resolve_left hs
  rw [Nat.shiftLeft_eq] at hRaw
  have hR : (coefficient row (first-2):ℝ)*2^bits ≤ (coefficient row (first-1):ℝ)*numerator := by
    exact_mod_cast hRaw
  let y := modulus numerator bits
  have hy : 0 < y := modulus_pos hp
  have hc : (coefficient row (first-2):ℝ) ≤ (coefficient row (first-1):ℝ)*y := by
    change _ ≤ (coefficient row (first-1):ℝ)*((numerator:ℝ)/2^bits)
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact hR
  have hpow : y^(first-1)=y^(first-2)*y := by
    rw [←pow_succ]
    exact congrArg (fun i : ℕ => y^i) (by omega)
  change (coefficient row (first-2):ℝ)*y^(first-2) ≤ (coefficient row (first-1):ℝ)*y^(first-1)
  calc
    _ ≤ ((coefficient row (first-1):ℝ)*y)*y^(first-2) := mul_le_mul_of_nonneg_right hc (pow_nonneg hy.le _)
    _ = _ := by rw [hpow]; ring

private theorem rightShoulderOK_sound (row : List ℕ) (numerator bits stop : ℕ) (hp : 0 < numerator)
    (h : rightShoulderOK row numerator bits stop = true) :
    row.length ≤ stop+1 ∨ amplitude row (modulus numerator bits) (stop+1) ≤ amplitude row (modulus numerator bits) stop := by
  by_cases hs : row.length ≤ stop+1
  · exact Or.inl hs
  refine Or.inr ?_
  unfold rightShoulderOK at h
  have hRaw := (of_decide_eq_true h).resolve_left hs
  rw [Nat.shiftLeft_eq] at hRaw
  have hR : (coefficient row (stop+1):ℝ)*numerator ≤ (coefficient row stop:ℝ)*2^bits := by
    exact_mod_cast hRaw
  let y := modulus numerator bits
  have hy : 0 < y := modulus_pos hp
  have hc : (coefficient row (stop+1):ℝ)*y ≤ (coefficient row stop:ℝ) := by
    change (coefficient row (stop+1):ℝ)*((numerator:ℝ)/2^bits) ≤ _
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    exact hR
  change (coefficient row (stop+1):ℝ)*y^(stop+1) ≤ (coefficient row stop:ℝ)*y^stop
  calc
    _ = ((coefficient row (stop+1):ℝ)*y)*y^stop := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg hy.le _)

private theorem light_rounded_eq (row : List ℕ) (numerator bits : ℕ) (upper : Bool) :
    rounded numerator bits upper row =
      LongCycleFinite.rounded ⟨-(Int.ofNat numerator),bits⟩ upper (row.map Int.ofNat) := by
  induction row generalizing upper with
  | nil => cases upper <;> rfl
  | cons c row ih => cases upper <;> simp [rounded,LongCycleFinite.rounded,mulDown,mulUp,ih]

theorem evaluate_eq_ofCoeffs (row : List ℕ) (x : ℝ) :
    evaluate x row = (ofCoeffs (row.map Int.ofNat)).eval x := by
  induction row with
  | nil => simp [evaluate,ofCoeffs]
  | cons c row ih => simp [evaluate,ofCoeffs,ih]

private theorem signedRounded_sound (negative : Bool) (row : List ℕ) (numerator bits : ℕ)
    (h : 0 < signedRounded negative row numerator bits) :
    0 < sign negative*evaluate (-modulus numerator bits) row := by
  let point : LongCycleFinite.Dyadic := ⟨-(Int.ofNat numerator),bits⟩
  have hpoint : point.value = -modulus numerator bits := by
    simp [point,LongCycleFinite.Dyadic.value,modulus,neg_div]
  have hsign : LongCycleFinite.roundedSign negative (row.map Int.ofNat) point = true := by
    refine Bool.and_eq_true_iff.mpr ⟨by simp [point],?_⟩
    cases negative
    · simpa [point,signedRounded,light_rounded_eq] using h
    · simpa [point,signedRounded,light_rounded_eq] using h
  have hl := LongCycleFinite.roundedSign_sound negative (row.map Int.ofNat) point hsign
  rw [hpoint,←evaluate_eq_ofCoeffs] at hl
  cases negative
  · simpa [sign] using hl
  · have hneg : evaluate (-modulus numerator bits) row < 0 := hl
    simpa [sign] using neg_pos.mpr hneg

/-- A checked directed active block determines the sign of the exact
full polynomial at the original dyadic endpoint. -/
theorem active_sign_sound (negative : Bool) (row : List ℕ) (hshape : rowShapeOK row=true)
    (numerator bits first stop : ℕ) (h : activeSignOK negative row numerator bits first stop=true) :
    0 < sign negative*(ofCoeffs (row.map Int.ofNat)).eval (-modulus numerator bits) := by
  simp only [activeSignOK,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hnum,hab,hb⟩,hl⟩,hr⟩,hpl⟩,hpr⟩,hround⟩ := h
  have hy := modulus_pos (bits:=bits) hnum
  have hsum := signed_slice_lower row hshape hy hab.le hb negative
    (leftShoulderOK_sound row numerator bits first hnum hl)
    (rightShoulderOK_sound row numerator bits stop hnum hr) hpl hpr
  have hblock := signedRounded_sound (Bool.xor negative (odd first)) ((row.drop first).take (stop-first))
    numerator bits hround
  rw [←evaluate_eq_ofCoeffs]
  exact (mul_pos (pow_pos hy first) hblock).trans_le hsum

#print axioms active_sign_sound
end OpenMathResearch.LongCycleExcedances.FiniteSigns

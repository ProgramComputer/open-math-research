import RationalAmplitudeArithmetic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances.RationalAmplitude
open Finset Real

/-- The integer ceiling gives a bound independently of the precision choice. -/
theorem ceilDiv_mul_ge (a b : ℕ) (hb : 0 < b) : a ≤ ceilDiv a b*b := by
  have h := Nat.mod_add_div (a+b-1) b
  have hm := Nat.mod_lt (a+b-1) hb
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

theorem ceilDiv_real_ge (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ ceilDiv a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast ceilDiv_mul_ge a b hb

private lemma ratCast_num_toNat (q : Rat) (hq : 0 ≤ q) :
    (q:ℝ) = (q.num.toNat:ℝ)/q.den := by
  have hcast : (q.num.toNat:ℝ) = (q.num:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [Rat.cast_def, hcast]

theorem roundUp_upper (q : Rat) (hq : 0 ≤ q) :
    (q:ℝ) ≤ (roundUp q:ℝ)/scale := by
  apply (le_div_iff₀ (by norm_num [scale])).mpr
  have h := ceilDiv_real_ge (q.num.toNat*scale) q.den q.den_pos
  rw [ratCast_num_toNat q hq]
  push_cast at h
  simpa only [div_mul_eq_mul_div,roundUp] using h

theorem sqrtRoundUp_upper (q : Rat) (hq : 0 ≤ q) :
    Real.sqrt (q:ℝ) ≤ (sqrtRoundUp q:ℝ)/scale := by
  have hbound : q.num.toNat*scale^2 ≤ (sqrtRoundUp q)^2*q.den := by
    unfold sqrtRoundUp
    dsimp only
    split
    · rename_i hsquare
      simpa only [pow_two] using hsquare.symm.le
    · exact (Nat.div_lt_iff_lt_mul q.den_pos).mp (Nat.lt_succ_sqrt' _) |>.le
  have hs : (0:ℝ) < scale := by norm_num [scale]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  rw [ratCast_num_toNat q hq, div_pow, div_le_div_iff₀ (by exact_mod_cast q.den_pos)
    (pow_pos hs _)]
  exact_mod_cast hbound

theorem pi_enclosure : (piLower:ℝ) ≤ π ∧ π ≤ (piUpper:ℝ) := by
  constructor
  · norm_num [piLower]
    linarith only [pi_gt_d6]
  · norm_num [piUpper]
    linarith only [pi_lt_d4]

/-- The intended real value of a relative dyadic. -/
def UpDyadic.value (x : UpDyadic) : ℝ := (x.mantissa:ℝ)*(2:ℝ)^x.exponent

theorem UpDyadic.value_nonneg (x : UpDyadic) : 0 ≤ x.value := by
  unfold UpDyadic.value
  positivity

/-- An arbitrary signed shift gives an outward-rounded real value. -/
theorem relativeCeiling_upper (a b : ℕ) (e : ℤ) (hb : 0 < b) :
    (a:ℝ)/b*(2:ℝ)^e ≤ (relativeCeiling a b e).value := by
  by_cases ha : a=0
  · simp [relativeCeiling,ha,UpDyadic.value]
  unfold relativeCeiling
  rw [if_neg ha]
  let s : ℤ := 64-((a.log2:ℤ)-b.log2)
  change _ ≤ (if 0≤s then ⟨ceilDiv (a*2^s.toNat) b,e-s⟩ else
    ⟨ceilDiv a (b*2^(-s).toNat),e-s⟩ : UpDyadic).value
  by_cases hs : 0≤s
  · rw [if_pos hs]
    change _ ≤ (ceilDiv (a*2^s.toNat) b:ℝ)*(2:ℝ)^(e-s)
    calc
      _ = ((a*2^s.toNat:ℕ):ℝ)/b*(2:ℝ)^(e-s) := by
        push_cast
        rw [← zpow_natCast,Int.toNat_of_nonneg hs,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
        field_simp
        change (2:ℝ)^e * (2:ℝ)^((a.log2:ℤ)-b.log2) =
          (2:ℝ)^(64:ℤ) * (2:ℝ)^(e-s)
        rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
        congr 1
        dsimp [s]
        omega
      _ ≤ _ := mul_le_mul_of_nonneg_right (ceilDiv_real_ge _ _ hb) (by positivity)
  · rw [if_neg hs]
    change _ ≤ (ceilDiv a (b*2^(-s).toNat):ℝ)*(2:ℝ)^(e-s)
    have hsn : 0 ≤ -s := by omega
    calc
      _ = (a:ℝ)/((b*2^(-s).toNat:ℕ):ℝ)*(2:ℝ)^(e-s) := by
        push_cast
        rw [← zpow_natCast,Int.toNat_of_nonneg hsn,zpow_neg,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
        field_simp
        change (2:ℝ)^e * (2:ℝ)^((a.log2:ℤ)-b.log2) =
          (2:ℝ)^(64:ℤ) * (2:ℝ)^(e-s)
        rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
        congr 1
        dsimp [s]
        omega
      _ ≤ _ := mul_le_mul_of_nonneg_right (ceilDiv_real_ge _ _ (by positivity)) (by positivity)

theorem relativeRat_upper (q : Rat) (hq : 0 ≤ q) : (q:ℝ) ≤ (relativeRat q).value := by
  rw [ratCast_num_toNat q hq]
  simpa only [zpow_zero, mul_one, relativeRat] using
    (relativeCeiling_upper q.num.toNat q.den 0 q.den_pos)

theorem UpDyadic.mulUp_upper (x y : UpDyadic) :
    x.value*y.value ≤ (x.mulUp y).value := by
  calc
    _ = ((x.mantissa*y.mantissa:ℕ):ℝ)/1*(2:ℝ)^(x.exponent+y.exponent) := by
      unfold UpDyadic.value
      push_cast
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      ring
    _ ≤ _ := by
      simpa only [Nat.cast_one,UpDyadic.mulUp] using
        relativeCeiling_upper (x.mantissa*y.mantissa) 1 (x.exponent+y.exponent) (by decide)

theorem UpDyadic.mulRatio_upper (x : UpDyadic) (a b : ℕ) (hb : 0 < b) :
    x.value*((a:ℝ)/b) ≤ (x.mulRatio a b).value := by
  calc
    _ = ((x.mantissa*a:ℕ):ℝ)/b*(2:ℝ)^x.exponent := by
      unfold UpDyadic.value
      push_cast
      ring
    _ ≤ _ := relativeCeiling_upper _ _ _ hb

theorem UpDyadic.powUp_upper (x : UpDyadic) (n : ℕ) :
    x.value^n ≤ (x.powUp n).value := by
  induction n with
  | zero => norm_num [UpDyadic.powUp,UpDyadic.value]
  | succ n ih =>
    rw [pow_succ,UpDyadic.powUp]
    exact (mul_le_mul_of_nonneg_right ih x.value_nonneg).trans (UpDyadic.mulUp_upper _ _)

theorem UpDyadic.toFixed_upper (x : UpDyadic) :
    x.value ≤ (x.toFixed:ℝ)/scale := by
  apply (le_div_iff₀ (by norm_num [scale])).mpr
  have hscale : (scale:ℝ) = (2:ℝ)^(64:ℤ) := by norm_num [scale]
  rw [UpDyadic.value,hscale,mul_assoc,←zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  unfold UpDyadic.toFixed
  dsimp only
  let s : ℤ := x.exponent+64
  change (x.mantissa:ℝ)*(2:ℝ)^s ≤ (if 0≤s then x.mantissa*2^s.toNat else
    ceilDiv x.mantissa (2^(-s).toNat) : ℕ)
  by_cases hs : 0≤s
  · rw [if_pos hs]
    push_cast
    rw [← zpow_natCast,Int.toNat_of_nonneg hs]
  · rw [if_neg hs]
    have hsn : 0 ≤ -s := by omega
    have h := ceilDiv_real_ge x.mantissa (2^(-s).toNat) (by positivity)
    push_cast at h
    rw [← zpow_natCast,Int.toNat_of_nonneg hsn,zpow_neg,div_inv_eq_mul] at h
    exact h

/-- The numerical box result makes both scalar comparisons available to the
analytic reader. The prefactor check is explicit, so tick selection is not
part of the logical assumption. -/
theorem readBox {a b : ℕ} {e : HeightEnvelope} {g : CutoffGroup}
    (h : checkBox a b e g = true) :
    let v := quotientIsolated b g.first
    let f := prefactor ((e.radius:Rat)/scale) g.last v
    let m := prefactorTick (roundUp f)
    f ≤ expTaylorLower (1/8)^m ∧
      (m:Rat)/8 + amplitude e g - penalty a g (gain v) < -5 := by
  unfold checkBox at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.2,h.2⟩

/-- A proof that the ledger accepted yields the check for any selected box. -/
theorem boxAccepted {a b : ℕ} {g : CutoffGroup} (h : allBoxes = true)
    (hab : (a,b) ∈ heightPairs) (hg : g ∈ cutoffGroups) :
    checkBox a b (heightEnvelope a b) g = true := by
  have hh := (Array.all_eq_true_iff_forall_mem.mp h) (a,b) hab
  exact (Array.all_eq_true_iff_forall_mem.mp hh) g hg

private lemma ratTaylor_one_eighth :
    expTaylorLower (1/8) = ∑ j ∈ range 13, (1/8:Rat)^j / j.factorial := by
  decide +kernel

/-- A certified prefactor bound yields a real logarithmic charge. -/
theorem prefactor_log_upper {f : Rat} {m : ℕ} (hf : 0 < f)
    (hm : f ≤ expTaylorLower (1/8)^m) : Real.log (f:ℝ) ≤ (m:ℝ)/8 := by
  have ht : (expTaylorLower (1/8):ℝ) ≤ Real.exp (1/8) := by
    rw [ratTaylor_one_eighth]
    push_cast
    exact sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8) 13
  have htn : 0 ≤ (expTaylorLower (1/8):ℝ) := by
    exact_mod_cast (show 0 ≤ expTaylorLower (1/8) by decide +kernel)
  have hr : (f:ℝ) ≤ Real.exp ((m:ℝ)/8) := by
    rw [div_eq_mul_inv, Real.exp_nat_mul]
    exact (by exact_mod_cast hm : (f:ℝ) ≤ (expTaylorLower (1/8):ℝ)^m).trans
      (pow_le_pow_left₀ htn (by simpa only [one_div] using ht) m)
  exact (Real.log_le_iff_le_exp (by exact_mod_cast hf)).mpr hr

private lemma ratTaylor_one_half :
    expTaylorLower (1/2) = ∑ j ∈ range 13, (1/2:Rat)^j / j.factorial := by
  decide +kernel

private lemma ratTaylor_one_quarter :
    expTaylorLower (1/4) = ∑ j ∈ range 13, (1/4:Rat)^j / j.factorial := by
  decide +kernel

private theorem negativeExp_upper {x : Rat}
    (hpos : 0 < expTaylorLower x)
    (hbound : (expTaylorLower x:ℝ) ≤ Real.exp (x:ℝ)) :
    Real.exp (-(x:ℝ)) ≤ (relativeRat (1/expTaylorLower x)).value := by
  calc
    Real.exp (-(x:ℝ)) = 1/Real.exp (x:ℝ) := by rw [Real.exp_neg, one_div]
    _ ≤ (1:ℝ)/(expTaylorLower x:ℝ) := by
      apply (div_le_div_iff₀ (Real.exp_pos _) (by exact_mod_cast hpos)).2
      simpa only [one_mul] using hbound
    _ ≤ _ := by
      simpa only [Rat.cast_div,Rat.cast_one] using
        relativeRat_upper (1/expTaylorLower x) (div_nonneg (by decide) hpos.le)

theorem halfNegativeUpper_bound : Real.exp (-1/2) ≤ halfNegativeUpper.value := by
  have hp : 0 < expTaylorLower (1/2) := by decide +kernel
  have ht : (expTaylorLower (1/2):ℝ) ≤ Real.exp (1/2) := by
    rw [ratTaylor_one_half]
    push_cast
    exact sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2) 13
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, neg_div, halfNegativeUpper] using
    (negativeExp_upper hp (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using ht))

theorem quarterNegativeUpper_bound : Real.exp (-1/4) ≤ quarterNegativeUpper.value := by
  have hp : 0 < expTaylorLower (1/4) := by decide +kernel
  have ht : (expTaylorLower (1/4):ℝ) ≤ Real.exp (1/4) := by
    rw [ratTaylor_one_quarter]
    push_cast
    exact sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4) 13
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, neg_div, quarterNegativeUpper] using
    (negativeExp_upper hp (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using ht))

/-- The relative power calculation keeps the real exponential upper bound. -/
theorem exp_integer_upper (x : ℝ) (a : ℕ) (d : UpDyadic)
    (hd : Real.exp x ≤ d.value) : Real.exp ((a:ℝ)*x) ≤ (d.powUp a).value := by
  rw [Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos x).le hd a).trans (d.powUp_upper a)

theorem exp_lt_one_hundredth_of_lt_neg_five {x : ℝ} (hx : x < -5) :
    Real.exp x < 1/100 := by
  have ht := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5) 7
  have hpos : (100:ℝ) < Real.exp 5 := by
    norm_num [Finset.sum_range_succ] at ht
    linarith
  calc
    Real.exp x < Real.exp (-5) := Real.exp_lt_exp.mpr hx
    _ = 1/Real.exp 5 := by rw [Real.exp_neg, one_div]
    _ < 1/100 := by
      apply (div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)).2
      simpa only [one_mul] using hpos

#print axioms boxAccepted
#print axioms sqrtRoundUp_upper
#print axioms halfNegativeUpper_bound
#print axioms quarterNegativeUpper_bound
#print axioms exp_integer_upper
#print axioms prefactor_log_upper
#print axioms exp_lt_one_hundredth_of_lt_neg_five
#print axioms relativeCeiling_upper
#print axioms UpDyadic.toFixed_upper
#print axioms readBox
end OpenMathResearch.LongCycleExcedances.RationalAmplitude

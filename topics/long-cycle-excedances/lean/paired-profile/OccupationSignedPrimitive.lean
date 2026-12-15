import ActualOccupiedValue
import RepositoryNumeratorVariation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real CycleProbability
open scoped PowerSeries

/-- A degree `j+1` contribution of one nondistinguished pole, with the
same principal phase factor as in `principalCenteredRow`. -/
def centeredPrincipalPrimitive (k j : ℕ) (θ : ℝ) (q : ℤ) : ℂ :=
  PowerSeries.coeff (R := ℂ) (j+1) (occupiedPrimitive k (cos θ) (sin θ) 0 q) *
    pairedPoleDenom (cos θ) (sin θ) 0 ^ (j+1)

/-- Use the principal complex argument. At positive lattice index `q`
the signed odd pole is at least 3. At negative index it is at most −1,
and the argument is negative whenever `sin θ` is positive. -/
def centeredPrincipalPhase (j : ℕ) (θ : ℝ) (q : ℤ) : ℝ :=
  let φ := Complex.arg (pairedPoleDenom (cos θ) (sin θ) q)
  if 0 < q then (j:ℝ)*φ - ((j+1:ℕ):ℝ)*θ else (j:ℝ)*|φ| + ((j+1:ℕ):ℝ)*θ

private theorem inverse_pole_power (w : ℂ) (j : ℕ) :
    w⁻¹^j = (‖w⁻¹‖:ℂ)^j * Complex.exp (-(j:ℂ)*(Complex.arg w:ℂ)*Complex.I) := by
  have hPolar : (‖w‖:ℂ) * Complex.exp ((Complex.arg w:ℂ)*Complex.I) = w :=
    Complex.norm_mul_exp_arg_mul_I w
  have hi : w⁻¹ = (‖w⁻¹‖:ℂ) * Complex.exp (-(Complex.arg w:ℂ)*Complex.I) := by
    calc
      _ = ((‖w‖:ℂ) * Complex.exp ((Complex.arg w:ℂ)*Complex.I))⁻¹ :=
        congrArg Inv.inv hPolar.symm
      _ = _ := by
        rw [mul_inv_rev, norm_inv, Complex.ofReal_inv, ← Complex.exp_neg, neg_mul]
        ring
  calc
    _ = ((‖w⁻¹‖:ℂ) * Complex.exp (-(Complex.arg w:ℂ)*Complex.I))^j :=
      congrArg (fun v : ℂ => v^j) hi
    _ = _ := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 1
      congr 1
      ring

private theorem principal_pole_power (θ : ℝ) (m : ℕ) :
    pairedPoleDenom (cos θ) (sin θ) 0 ^ m = Complex.exp ((m:ℂ)*(θ:ℂ)*Complex.I) := by
  have h : pairedPoleDenom (cos θ) (sin θ) 0 = Complex.exp ((θ:ℂ)*Complex.I) := by
    rw [Complex.exp_mul_I]
    simp [pairedPoleDenom, mul_comm]
  rw [h, ← Complex.exp_nat_mul, mul_assoc]

private theorem centered_principal_primitive_raw {k : ℕ} (hk : 2 ≤ k) (j : ℕ)
    {θ : ℝ} (hS : 0 < sin θ) (q : ℤ) :
    let w := pairedPoleDenom (cos θ) (sin θ) q
    (centeredPrincipalPrimitive k j θ q).re =
      originalNumeratorCoeff k (j+1) * ‖w⁻¹‖^j *
        sin (((j+1:ℕ):ℝ)*θ - (j:ℝ)*Complex.arg w) / (2*(q:ℝ)*sin θ) := by
  let w := pairedPoleDenom (cos θ) (sin θ) q
  let d : ℝ := 2*(q:ℝ)*sin θ
  let b := originalNumeratorCoeff k (j+1)
  let x : ℝ := ((j+1:ℕ):ℝ)*θ - (j:ℝ)*Complex.arg w
  have hInvD : (w - pairedPoleDenom (cos θ) (sin θ) 0)⁻¹ = (d:ℂ)⁻¹*(-Complex.I) := by
    have hd : w - pairedPoleDenom (cos θ) (sin θ) 0 = Complex.I*(d:ℂ) := by
      rw [show w = pairedPoleDenom (cos θ) (sin θ) q from rfl, pairedPoleDenom_sub]
      simp [d, mul_assoc]
    rw [hd, mul_inv_rev, Complex.inv_I]
  have hExp : Complex.exp (-(j:ℂ)*(Complex.arg w:ℂ)*Complex.I) *
      Complex.exp (((j+1:ℕ):ℂ)*(θ:ℂ)*Complex.I) = Complex.exp ((x:ℂ)*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    unfold x
    push_cast
    ring
  have hCoeff : centeredPrincipalPrimitive k j θ q =
      ((b*‖w⁻¹‖^j/d:ℝ):ℂ) * (Complex.exp ((x:ℂ)*Complex.I)*(-Complex.I)) := by
    unfold centeredPrincipalPrimitive occupiedPrimitive
    rw [finite_cycle_primitive_coeff _ _ (pairedPoleDenom_ne_zero _ hS.ne' q),
      coeff_cutoffCycleNumerator_eq_original hk, principal_pole_power]
    change ((w⁻¹^j / (w - pairedPoleDenom (cos θ) (sin θ) 0))*(b:ℂ)) * _ = _
    rw [div_eq_mul_inv, inverse_pole_power, hInvD]
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, div_eq_mul_inv]
    rw [← hExp]
    ring
  change (centeredPrincipalPrimitive k j θ q).re = b*‖w⁻¹‖^j*sin x/d
  rw [hCoeff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, mul_neg, mul_one,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- The real centered coefficient is the same signed sine expression on
both halves of the odd-pole lattice, with a positive gap denominator. -/
theorem centered_principal_primitive_real {k : ℕ} (hk : 2 ≤ k) (j : ℕ)
    {θ : ℝ} (hS : 0 < sin θ) {q : ℤ} (hq : q ≠ 0) :
    let w := pairedPoleDenom (cos θ) (sin θ) q
    (centeredPrincipalPrimitive k j θ q).re =
      -originalNumeratorCoeff k (j+1) * ‖w⁻¹‖^j * sin (centeredPrincipalPhase j θ q) /
        (2 * |(q:ℝ)| * sin θ) := by
  rw [centered_principal_primitive_raw hk j hS q]
  let φ := Complex.arg (pairedPoleDenom (cos θ) (sin θ) q)
  change _ * sin (((j+1:ℕ):ℝ)*θ-(j:ℝ)*φ) / _ = _
  unfold centeredPrincipalPhase
  by_cases qp : 0 < q
  · rw [if_pos qp, abs_of_pos (by exact_mod_cast qp : (0:ℝ)<q)]
    change _ * sin (((j+1:ℕ):ℝ)*θ-(j:ℝ)*φ) / _ = _ * sin ((j:ℝ)*φ-((j+1:ℕ):ℝ)*θ) / _
    rw [show (j:ℝ)*φ-((j+1:ℕ):ℝ)*θ = -(((j+1:ℕ):ℝ)*θ-(j:ℝ)*φ) by ring, Real.sin_neg]
    ring
  · have qn : q < 0 := by omega
    have hφ : φ < 0 := by
      apply Complex.arg_neg_iff.mpr
      have hp : (2*(q:ℝ)+1) < 0 := by exact_mod_cast (show 2*q+1<0 by omega)
      simpa [pairedPoleDenom, Complex.add_im, Complex.mul_im, Complex.mul_re, ← Complex.ofReal_sin] using
        mul_neg_of_neg_of_pos hp hS
    rw [if_neg qp, abs_of_neg (by exact_mod_cast qn : (q:ℝ)<0)]
    change _ * sin (((j+1:ℕ):ℝ)*θ-(j:ℝ)*φ) / _ = _ * sin ((j:ℝ)*|φ|+((j+1:ℕ):ℝ)*θ) / _
    rw [abs_of_neg hφ, show (j:ℝ)*(-φ)+((j+1:ℕ):ℝ)*θ = ((j+1:ℕ):ℝ)*θ-(j:ℝ)*φ by ring]
    rw [show 2*(-(q:ℝ))*sin θ = -(2*(q:ℝ)*sin θ) by ring, div_neg]
    ring

/-- The cutoff atom has a positive numerator coefficient. The regular
degrees before twice the cutoff have negative numerator coefficients. -/
def centeredPrincipalSignedSine (k j : ℕ) (θ : ℝ) (q : ℤ) : ℝ :=
  if j+1=k then sin (centeredPrincipalPhase j θ q) else -sin (centeredPrincipalPhase j θ q)

/-- A cap on the appropriate signed sine bounds the actual loss in the
principal real coefficient. At degree `2*k` a different estimate is needed. -/
theorem centered_principal_primitive_loss_le {k j : ℕ} (hk : 2 ≤ k)
    (hdegree : k ≤ j+1) (hdouble : j+1 < 2*k) {θ : ℝ} (hS : 0 < sin θ)
    {q : ℤ} (hq : q ≠ 0) {cap : ℝ} (hcap : centeredPrincipalSignedSine k j θ q ≤ cap) :
    let w := pairedPoleDenom (cos θ) (sin θ) q;
    -(centeredPrincipalPrimitive k j θ q).re ≤
      |originalNumeratorCoeff k (j+1)| * ‖w⁻¹‖^j * cap / (2 * |(q:ℝ)| * sin θ) := by
  let w := pairedPoleDenom (cos θ) (sin θ) q
  let b := originalNumeratorCoeff k (j+1)
  let d : ℝ := 2 * |(q:ℝ)| * sin θ
  let φ := centeredPrincipalPhase j θ q
  change -(centeredPrincipalPrimitive k j θ q).re ≤ |b| * ‖w⁻¹‖^j * cap / d
  have hd : (0:ℝ) ≤ d := by unfold d; positivity
  have hscale : 0 ≤ |b| * ‖w⁻¹‖^j := by positivity
  calc
    _ = |b| * ‖w⁻¹‖^j * centeredPrincipalSignedSine k j θ q / d := by
      rw [centered_principal_primitive_real hk j hS hq]
      unfold centeredPrincipalSignedSine
      by_cases hs : j+1=k
      · have hb : 0 ≤ b := by
          dsimp only [b]
          rw [hs,originalNumeratorCoeff_at_cutoff hk]
          positivity
        rw [if_pos hs,abs_of_nonneg hb]
        change -(-b*‖w⁻¹‖^j*sin φ/d) = b*‖w⁻¹‖^j*sin φ/d
        ring
      · have hb : b ≤ 0 := by
          dsimp only [b]
          rw [originalNumeratorCoeff_between hk (by omega : k<j+1) hdouble]
          have hs' : (1:ℝ) < ((j+1:ℕ):ℝ) := by exact_mod_cast (show 1<j+1 by omega)
          exact (div_neg_of_neg_of_pos (by norm_num) (by positivity)).le
        rw [if_neg hs,abs_of_nonpos hb]
        change -(-b*‖w⁻¹‖^j*sin φ/d) = -b*‖w⁻¹‖^j*(-sin φ)/d
        ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcap hscale) hd

#print axioms centered_principal_primitive_real
#print axioms centered_principal_primitive_loss_le
end OpenMathResearch.LongCycleExcedances

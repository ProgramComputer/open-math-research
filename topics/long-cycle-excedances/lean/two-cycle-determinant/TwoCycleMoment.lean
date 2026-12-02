import LongCycleBounds.PoleBridge
import LongCycleBounds.BandMoments
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real ComplexConjugate LongCycleBounds LongCycleBounds.Band
open private pair_conjugates conj_den from LongCycleBounds.PoleBridge

def twoCyclePole (θ : ℝ) (p : ℝ) : ℂ := ((cos θ:ℂ)+Complex.I*(p:ℂ)*(sin θ:ℂ))⁻¹

/-- Pairing the two signed odd half-lattices identifies the physical
permutation moment at every nonnegative height. -/
theorem two_cycle_moment_eq {θ : ℝ} (hS : 0 < sin θ) (hC : 0 ≤ cos θ)
    {m : ℕ} (hm : 2 ≤ m)
    (hsum : Summable (fun i : ℕ => twoCyclePole θ (2*(i:ℝ)+1)^m)) :
    let r := π/sin θ
    scaledMoment r (-exp (-(r*cos θ))) m =
      (∑' i : ℕ, twoCyclePole θ (2*(i:ℝ)+1)^m).re := by
  let r := π/sin θ
  let x := r*cos θ
  have hr : 0 < r := div_pos pi_pos hS
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hx : 0 ≤ x := mul_nonneg hr.le hC
  let f (i : ℤ) := ((r:ℂ)/PoleBridge.den x (2*(i:ℝ)+1))^m
  have pos (i : ℕ) : f i = twoCyclePole θ (2*(i:ℝ)+1)^m := by
    have hden : PoleBridge.den x (2*((i:ℤ):ℝ)+1)/(r:ℂ) =
        (cos θ:ℂ)+Complex.I*((2*(i:ℝ)+1:ℝ):ℂ)*(sin θ:ℂ) := by
      unfold PoleBridge.den
      have hπ : (π:ℂ) = (r:ℂ)*(sin θ:ℂ) := by
        exact_mod_cast (show π = r*sin θ from (div_mul_cancel₀ π hS.ne').symm)
      dsimp only [x]
      push_cast
      field_simp [hc]
      rw [hπ]
      ring
    unfold f twoCyclePole
    rw [←hden,inv_div]
  have pair (i : ℕ) : f (-(i+1:ℤ)) = conj (f i) := by
    dsimp only [f]
    rw [map_pow,map_div₀,Complex.conj_ofReal,conj_den]
    congr 3
    push_cast
    ring
  have hf : Summable (fun i : ℕ => f i) := by simpa only [pos] using hsum
  have paired := pair_conjugates f hf pair
  simp only [pos] at paired
  have hscale : (r:ℂ)^m*oddPoleSum m x = ∑' i : ℤ, f i := by
    unfold oddPoleSum
    rw [←tsum_mul_left]
    apply tsum_congr
    intro i
    dsimp only [f,PoleBridge.den]
    push_cast
    rw [div_pow]
    ring
  have hreal := congrArg Complex.re (hscale.trans paired)
  simp only [Complex.mul_re,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_ofNat,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at hreal
  change scaledMoment r (-exp (-x)) m = _
  rw [scaledMoment_poles m hm x r hx]
  linarith only [hreal]

#print axioms two_cycle_moment_eq
end OpenMathResearch.LongCycleExcedances

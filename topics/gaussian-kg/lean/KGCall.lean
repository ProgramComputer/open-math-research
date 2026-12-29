import KGClaim
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section
namespace Bonus

def step (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) * (n + 1 : ℝ≥0))⁻¹

lemma shock_eq {n : ℕ} (hn : 0 < n) : shock n = gaussianReal 0 (step n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold shock
  rw [gaussianReal_conv_gaussianReal, gaussianReal_map_const_mul, zero_add, mul_zero]
  congr 1
  apply NNReal.eq
  simp [step]
  field_simp
  <;> ring

lemma variance_sum {n : ℕ} (hn : 0 < n) :
    step n + ((n+1 : ℕ) : ℝ≥0)⁻¹ = (n : ℝ≥0)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply NNReal.eq
  simp [step]
  field_simp
  <;> ring

def P (v : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, f (x+z) ∂gaussianReal 0 v

def U (v : ℝ≥0) (x : ℝ) : ℝ := ∫ z : ℝ, max (x + z) 0 ∂gaussianReal 0 v

lemma affine_int (v : ℝ≥0) (x : ℝ) :
    Integrable (fun z => x+z) (gaussianReal 0 v) := by
  have h : Integrable (fun z : ℝ => z) (gaussianReal 0 v) :=
    integrable_of_mem_interior_integrableExpSet (by simp)
  exact (integrable_const x).add h

lemma affine_mean (v : ℝ≥0) (x : ℝ) : (∫ z, x+z ∂gaussianReal 0 v) = x := by
  have h : Integrable (fun z : ℝ => z) (gaussianReal 0 v) :=
    integrable_of_mem_interior_integrableExpSet (by simp)
  rw [integral_add (integrable_const x) h]
  simp

lemma call_int (v : ℝ≥0) (x : ℝ) :
    Integrable (fun z => max (x+z) 0) (gaussianReal 0 v) :=
  (affine_int v x).sup (integrable_const 0)

lemma u_nonneg (v : ℝ≥0) (x : ℝ) : 0 ≤ U v x :=
  integral_nonneg (fun _ => le_max_right _ _)

lemma u_ge (v : ℝ≥0) (x : ℝ) : x ≤ U v x := by
  exact (affine_mean v x).symm.le.trans
    (integral_mono (affine_int v x) (call_int v x) (fun _ => le_max_left _ _))

lemma u_mono (v : ℝ≥0) : Monotone (U v) :=
  fun x y h => integral_mono (call_int v x) (call_int v y)
    (fun _ => max_le_max (add_le_add h le_rfl) le_rfl)

lemma u_zero (x : ℝ) : U 0 x = max x 0 := by
  simp [U, gaussianReal_zero_var]

lemma combine (v w : ℝ≥0) (x : ℝ) : P v (U w) x = U (v+w) x := by
  have h : Integrable (fun z => max (x+z) 0) (gaussianReal 0 v ∗ gaussianReal 0 w) := by
    rw [gaussianReal_conv_gaussianReal, zero_add]
    exact call_int _ _
  have e := integral_conv h
  rw [gaussianReal_conv_gaussianReal, zero_add] at e
  simpa only [P, U, add_assoc] using e.symm

lemma scale (v : ℝ≥0) (c x : ℝ) (hc : 0 ≤ c) (hv : c^2 = v) :
    U v (c*x) = c * U 1 x := by
  have e : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_one, mul_zero]
    congr 1
    exact NNReal.eq hv
  unfold U
  rw [← e, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_add]

end Bonus

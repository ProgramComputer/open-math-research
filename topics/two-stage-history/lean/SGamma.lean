import GMoment

/-!
# The moment identity in the scaled variable

Write Y = r X and M(f) = (U²f)(0). The identity
M(Y f) = M(2 f + X f') is integration by parts for a gamma
weight in Y. We derive it algebraically from T U = U T = 1.
-/

noncomputable section
namespace Threshold.Lag
open Polynomial

def Y (r : ℝ) : ℝ[X] := C r * X

def M (r : ℝ) (f : ℝ[X]) : ℝ := (U r (U r f)).eval 0

lemma M_add (r : ℝ) (f g : ℝ[X]) : M r (f+g) = M r f + M r g := by
  simp only [M,U_add,eval_add]

lemma M_sub (r : ℝ) (f g : ℝ[X]) : M r (f-g) = M r f - M r g := by
  simp only [M,U_sub,eval_sub]

lemma M_C (r a : ℝ) (f : ℝ[X]) : M r (C a * f) = a * M r f := by
  simp only [M,U_const_mul,eval_mul,eval_C]

@[simp] lemma M_one (r : ℝ) : M r 1 = 1 := by
  have h : U r 1 = 1 := by simpa [T] using U_T r 1
  simp [M,h]

@[simp] lemma M_zero (r : ℝ) : M r 0 = 0 := by
  have h : U r 0 = 0 := by simpa [T] using U_T r 0
  simp [M,h]

lemma M_moment {r : ℝ} (hr : 0 < r) (f : ℝ[X]) :
    moment0 r (Y r * f) = M r f := by
  rw [Y,mul_assoc,moment0,U_const_mul,eval_mul,eval_C]
  change r * moment0 r (X * f) = _
  rw [moment_X_mul,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  rfl

def E (f : ℝ[X]) : ℝ[X] := X * derivative f

lemma parts {r : ℝ} (hr : 0 < r) (f : ℝ[X]) :
    M r (Y r * f) = 2 * M r f + M r (E f) := by
  have h : moment0 r (T r (Y r * (Y r * f))) = 0 := by
    simp [moment0,Y]
  have he : T r (Y r * (Y r * f)) = Y r * (Y r * f - (C 2 * f + E f)) := by
    have hc : C r⁻¹ * C r = (1 : ℝ[X]) := by rw [← map_mul, inv_mul_cancel₀ hr.ne',map_one]
    simp only [T,Y,E,derivative_mul,derivative_C,derivative_X,map_ofNat]
    rw [show (0*X+C r*1)*(C r * X * f)+C r*X*((0*X+C r*1)*f+C r*X*derivative f) =
        C r * (2*C r*X*f+C r*X^2*derivative f) by ring,← mul_assoc (C r⁻¹), hc]
    ring
  rw [he,M_moment hr,M_sub,M_add,M_C] at h
  exact sub_eq_zero.mp h

/-- Adjoint raising and lowering operations at index a. -/
def up (r a : ℝ) (f : ℝ[X]) : ℝ[X] := C (a+2) * f + E f - Y r * f
def down (a : ℝ) (f : ℝ[X]) : ℝ[X] := C a * f - E f

lemma adjoint {r : ℝ} (hr : 0 < r) (a : ℝ) (f g : ℝ[X]) :
    M r (up r a f * g) = M r (f * down a g) := by
  have h := parts hr (f*g)
  rw [show E (f*g) = E f * g + f * E g by rw [E,E,E,derivative_mul]; ring, M_add] at h
  rw [up,sub_mul,add_mul,mul_assoc (C _),mul_assoc (Y r),M_sub,M_add,M_C,h,
    down,mul_sub,mul_left_comm f (C _),M_sub,M_C]
  ring

lemma commute (r a : ℝ) (f : ℝ[X]) :
    down (a+1) (up r a f) = up r (a-1) (down a f) + C (2*a+2)*f := by
  simp only [up, down, E, Y, map_sub, derivative_mul, derivative_X, derivative_C, map_add]
  simp only [map_mul, map_ofNat, map_one]
  ring

lemma down_C (a c : ℝ) (f : ℝ[X]) :
    down a (C c * f) = C c * down a f := by
  rw [down,down,E,E,derivative_C_mul]
  ring

lemma up_C (r a c : ℝ) (f : ℝ[X]) :
    up r a (C c * f) = C c * up r a f := by
  rw [up,up,E,E,derivative_C_mul]
  ring

end Threshold.Lag

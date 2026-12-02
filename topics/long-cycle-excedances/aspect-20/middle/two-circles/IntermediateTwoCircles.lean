import FourierOriginalDenominators
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real
open private gap_of_squared_gap from FourierOriginalDenominators

/-- A rescaled two-candidate choice yields a regular circle of radius
between (1+2.8/k)r and (1+3/k)r at every height, with an explicit
pointwise distance from every signed odd pole. -/
theorem intermediate_two_circle_gap {k s r : ℝ} (hk : 8 ≤ k) (hr : 0 < r)
    (hr2 : r^2=s^2+π^2) :
    ∃ R : ℝ, (1+(14/5)/k)*r ≤ R ∧ R ≤ (1+3/k)*r ∧
      ∀ w : ℂ, ‖w‖=R → ∀ l : ℤ,
        min ((3/100)*r/k) (π^2/r) ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖ := by
  have k0 : 0<k := by linarith
  let t := 3+9/(2*k)
  have ht : 3 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht0 : 0<t := by linarith
  let K := k/t
  have hK : 0<K := div_pos k0 ht0
  let u := K*(π/r)^2
  have hu : 0<u := mul_pos hK (pow_pos (div_pos pi_pos hr) _)
  let x := max 100 (1/u)
  have hx100 : 100≤x := le_max_left _ _
  have xu : 1≤x*u := (div_le_iff₀ hu).mp (le_max_right _ _)
  obtain ⟨a,_,alo,ahi,R,hR,eqR,gap⟩ :=
    original_odd_circle_modulus_gap (by linarith : 44≤x) hK hr hr2 xu
  have sq (A : ℝ) : A/K = A*t/k := by dsimp [K]; field_simp
  have loSq : (1+(14/5)/k)^2 ≤ 1+a/K := by
    apply le_trans _ (show 1+(48/25)/K ≤ 1+a/K by linarith only [div_le_div_of_nonneg_right alo hK.le])
    rw [sq]; dsimp [t]
    field_simp
    nlinarith only [k0]
  have hiSq : 1+a/K ≤ (1+3/k)^2 := by
    apply (show 1+a/K ≤ 1+2/K by linarith only [div_le_div_of_nonneg_right ahi hK.le]).trans
    rw [sq]; dsimp [t]
    apply le_of_eq
    field_simp
    ring
  have lo : (1+(14/5)/k)*r ≤ R := by
    apply (sq_le_sq₀ (by positivity) hR.le).mp
    rw [mul_pow,eqR,mul_comm]
    exact mul_le_mul_of_nonneg_left loSq (sq_nonneg r)
  have hi : R ≤ (1+3/k)*r := by
    apply (sq_le_sq₀ hR.le (by positivity)).mp
    rw [mul_pow,eqR,mul_comm ((1+3/k)^2)]
    exact mul_le_mul_of_nonneg_left hiSq (sq_nonneg r)
  refine ⟨R,lo,hi,?_⟩
  intro w hw l
  let d := min ((3/100)*r/k) (π^2/r)
  have dpos : 0 ≤ d := le_min (by positivity) (by positivity)
  have d1 : d ≤ (3/100)*r/k := min_le_left _ _
  have d2 : d ≤ π^2/r := min_le_right _ _
  have dr : d≤r := d1.trans ((div_le_iff₀ k0).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hk hr.le,hr]))
  have kfrac : 3/k ≤ 1/2 := (div_le_iff₀ k0).mpr (by linarith only [hk])
  have hi' : R ≤ (3/2)*r := hi.trans (mul_le_mul_of_nonneg_right
    (show 1+3/k ≤ 3/2 by linarith only [kfrac]) hr.le)
  have e := mul_le_mul_of_nonneg_left (show 2*R+d ≤ 4*r by linarith only [hi',dr]) dpos
  have left : d*(4*r) ≤ (1/25)*r^2/K := by
    have tlo := mul_le_mul_of_nonneg_right ht (div_nonneg (sq_nonneg r) k0.le)
    calc
      _ ≤ ((3/100)*r/k)*(4*r) := mul_le_mul_of_nonneg_right d1 (by positivity)
      _ = (1/25)*(3*(r^2/k)) := by ring
      _ ≤ (1/25)*(t*(r^2/k)) := mul_le_mul_of_nonneg_left tlo (by norm_num)
      _ = _ := by rw [sq]; ring
  have right : d*(4*r) ≤ (4*u)*r^2/K := by
    apply (mul_le_mul_of_nonneg_right d2 (by positivity : 0 ≤ 4*r)).trans_eq
    dsimp [u]
    field_simp
  have choice : min (1/25:ℝ) (4/x) = min (1/25:ℝ) (4*u) := by
    by_cases high : 1/u ≤ 100
    · rw [show x=100 from max_eq_left high]
      have h := (div_le_iff₀ hu).mp high
      rw [min_eq_left (by linarith only [h] : (1/25:ℝ) ≤ 4*u)]
      norm_num
    · rw [show x=1/u from max_eq_right (le_of_not_ge high)]
      rw [div_div_eq_mul_div,div_one]
  apply gap_of_squared_gap w _ R d _ hw (gap l)
  rw [choice]
  by_cases h : (1/25:ℝ) ≤ 4*u
  · rw [min_eq_left h]
    exact e.trans left
  · rw [min_eq_right (le_of_not_ge h)]
    exact e.trans right

/-- When the first nonprincipal pole already lies outside the larger test
radius, the outer endpoint separates both principal poles from all others. -/
theorem intermediate_isolated_circle_gap {k s r : ℝ} (hk : 8 ≤ k) (hr : 0 < r)
    (hr2 : r^2=s^2+π^2) (hisol : ((1+4/k)*r)^2 ≤ s^2+9*π^2)
    (w : ℂ) (hw : ‖w‖=(1+3/k)*r) (l : ℤ) :
    r/k ≤ ‖w-(⟨s,(2*(l:ℝ)+1)*π⟩:ℂ)‖ := by
  let p : ℂ := ⟨s,(2*(l:ℝ)+1)*π⟩
  have hk0 : 0 < k := by linarith
  have normSq : ‖p‖^2=s^2+(2*(l:ℝ)+1)^2*π^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp [p]
    ring
  have inner : r/k ≤ (1+3/k)*r-r := by
    have pos : 0 ≤ r/k := by positivity
    linarith only [pos, show (1+3/k)*r-r=3*(r/k) by ring]
  by_cases small : l=0 ∨ l= -1
  · have mm : (2*(l:ℝ)+1)^2=1 := by rcases small with h | h <;> subst l <;> norm_num
    have nr : ‖p‖=r := by nlinarith only [normSq,mm,hr2,hr,norm_nonneg p,
      show (2*(l:ℝ)+1)^2*π^2=π^2 by rw [mm,one_mul]]
    exact inner.trans (by simpa only [hw,nr] using norm_sub_norm_le w p)
  have mm : (9:ℝ) ≤ (2*(l:ℝ)+1)^2 := by
    have cases : l ≤ -2 ∨ 1 ≤ l := by omega
    rcases cases with h | h
    · have cast : (l:ℝ) ≤ -2 := by exact_mod_cast h
      exact (sq_le_sq₀ (by norm_num : (0:ℝ)≤3) (by linarith : 0 ≤ -(2*(l:ℝ)+1))).mpr
        (by linarith) |> fun H => by nlinarith only [H]
    · have cast : (1:ℝ) ≤ l := by exact_mod_cast h
      have H:= (sq_le_sq₀ (by norm_num : (0:ℝ)≤3) (by linarith : 0 ≤ 2*(l:ℝ)+1)).mpr
        (by linarith)
      nlinarith only [H]
  have out : (1+4/k)*r ≤ ‖p‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg p)).mp
    rw [normSq]
    exact hisol.trans (add_le_add_right (mul_le_mul_of_nonneg_right mm (sq_nonneg π)) _)
  have sub : r/k ≤ ‖p‖-(1+3/k)*r := by
    linarith only [out,show (1+4/k)*r-(1+3/k)*r=r/k by ring]
  exact sub.trans (by simpa only [hw,norm_sub_rev p w] using norm_sub_norm_le p w)

#print axioms intermediate_isolated_circle_gap

#print axioms intermediate_two_circle_gap
end OpenMathResearch.LongCycleExcedances

import IntermediatePoleRectangle
import LowerAspect13Harmonic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

open private pole_norm_on_half pole_norm_zero from NumeratorOddPoleMoment
open private normalizedOdd_anti normalizedOdd_nonneg normalizedOdd_den_lower
  from IntermediatePoleRectangle

private def signedPolePower (s : ℝ) (j : ℕ) (l : ℤ) : ℂ :=
  ((numeratorRadius s:ℂ)/numeratorPole s l)^j

/-- The logarithmic coefficient after removing the two principal poles. -/
def nonprincipalLogSeries (s : ℝ) (j : ℕ) : ℂ :=
  -((∑' i : ℕ, signedPolePower s j ((i+1:ℕ):ℤ))+
    (∑' i : ℕ, signedPolePower s j (-((i:ℤ)+2))))/(j:ℂ)

private theorem polePower_norm (s : ℝ) (j : ℕ) (l : ℤ) :
    ‖signedPolePower s j l‖ = (numeratorRadius s/‖numeratorPole s l‖)^j := by
  simp [signedPolePower,norm_pow,Real.norm_eq_abs,abs_of_pos (numeratorRadius_pos s)]

private theorem polePower_summable (s : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    Summable (signedPolePower s j) := by
  apply Summable.of_norm
  simp_rw [polePower_norm]
  exact (numerator_actual_pole_moment s hj).1

theorem numerator_log_split_principal (s : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    numeratorLogSeries s j = nonprincipalLogSeries s j -
      (((numeratorRadius s:ℂ)/numeratorPole s 0)^j+
        ((numeratorRadius s:ℂ)/numeratorPole s (-1))^j)/(j:ℂ) := by
  let f := signedPolePower s j
  have h := polePower_summable s hj
  have hplus : Summable (fun i : ℕ => f i) := h.comp_injective Int.ofNat_injective
  have hminus : Summable (fun i : ℕ => f (-((i:ℤ)+1))) := h.comp_injective (by
    intro x y hxy
    change -((x:ℤ)+1) = -((y:ℤ)+1) at hxy
    omega)
  have hplus' := hplus.tsum_eq_zero_add
  have hminus' := hminus.tsum_eq_zero_add
  simp only [Int.natCast_zero,Nat.cast_add,Nat.cast_one,zero_add] at hplus' hminus'
  have hm : (fun i : ℕ => f (-((i:ℤ)+1+1))) = fun i : ℕ => f (-((i:ℤ)+2)) := by
    funext i
    simp only [add_assoc,show (1:ℤ)+1=2 by decide]
  rw [hm] at hminus'
  have hp : (fun i : ℕ => f ((i:ℤ)+1)) = fun i : ℕ => f ((i+1:ℕ):ℤ) := by
    funext i
    simp only [Nat.cast_add,Nat.cast_one]
  rw [hp] at hplus'
  unfold numeratorLogSeries
  rw [if_neg (by omega),if_neg (by omega)]
  change -(∑' l : ℤ, f l)/(j:ℂ) = _
  rw [tsum_of_nat_of_neg_add_one hplus hminus,hplus',hminus']
  simp only [nonprincipalLogSeries,f,signedPolePower]
  ring

private theorem odd_square_tail_one (N : ℕ) :
    (∑ i ∈ range N, 1/((2:ℝ)*i+3)^2) ≤ 1/4-1/(4*((N:ℝ)+1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    have h : 1/((2:ℝ)*N+3)^2 ≤ 1/(4*((N:ℝ)+1))-1/(4*((N:ℝ)+2)) := by
      field_simp
      nlinarith [Nat.cast_nonneg (α:=ℝ) N]
    rw [show (N:ℝ)+1+1 = (N:ℝ)+2 by ring]
    linarith only [ih,h]

/-- A short tail bound for the actual remaining signed lattice. The first
remaining radius bounds all higher powers, and a telescoping sum bounds
the squared denominators. -/
theorem nonprincipal_log_series_bound (s : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    ‖nonprincipalLogSeries s j‖ ≤
      (numeratorRadius s/π)^2/(2*(j:ℝ)) * (normalizedOddRadius s 1)^(j-2) := by
  let f := signedPolePower s j
  let v (i : ℕ) := (normalizedOddRadius s (i+1))^j
  let B := (numeratorRadius s/π)^2*(normalizedOddRadius s 1)^(j-2)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (normalizedOdd_nonneg s 1) _)
  have hv (i : ℕ) : v i ≤ B*(1/((2:ℝ)*i+3)^2) := by
    let x := normalizedOddRadius s (i+1)
    have hx := normalizedOdd_nonneg s (i+1)
    have hρ : x ≤ normalizedOddRadius s 1 := normalizedOdd_anti s (by omega)
    have hd : (2*(i:ℝ)+3)*π ≤ ‖numeratorPole s ((i+1:ℕ):ℤ)‖ := by
      have h := normalizedOdd_den_lower s (i+1)
      push_cast at h ⊢
      convert h using 1
      ring
    have hbase : x ≤ numeratorRadius s/((2*(i:ℝ)+3)*π) :=
      div_le_div_of_nonneg_left (numeratorRadius_pos s).le (by positivity) hd
    have h := mul_le_mul (pow_le_pow_left₀ hx hbase 2) (pow_le_pow_left₀ hx hρ (j-2))
      (pow_nonneg hx _) (sq_nonneg _)
    change x^j ≤ _
    rw [show x^j = x^2*x^(j-2) by rw [←pow_add]; congr 1; omega]
    apply h.trans_eq
    dsimp only [B]
    field_simp [pi_ne_zero]
  have hsum : (∑' i : ℕ, v i) ≤ B/4 := by
    apply Real.tsum_le_of_sum_range_le (fun i => pow_nonneg (normalizedOdd_nonneg s _) _)
    intro N
    have h := sum_le_sum (fun i (_ : i ∈ range N) => hv i)
    rw [←mul_sum] at h
    have htail := odd_square_tail_one N
    have hbound : (∑ i ∈ range N, 1/((2:ℝ)*i+3)^2) ≤ 1/4 := by
      have hh : 0 ≤ 1/(4*((N:ℝ)+1)) := by positivity
      linarith only [htail,hh]
    exact h.trans ((mul_le_mul_of_nonneg_left hbound hB).trans_eq (by ring))
  have hplus (i : ℕ) : ‖f ((i+1:ℕ):ℤ)‖ = v i := polePower_norm s j _
  have hminus (i : ℕ) : ‖f (-((i:ℤ)+2))‖ = v i := by
    have hi : -((i:ℤ)+2) = -(((i+1:ℕ):ℤ))-1 := by push_cast; ring
    rw [hi,polePower_norm,pole_norm_on_half]
    rfl
  have hvs : Summable v := by
    have h := (numerator_actual_pole_moment s hj).1.comp_injective
      (show Function.Injective (fun i : ℕ => ((i+1:ℕ):ℤ)) from by
        intro x y hxy
        change ((x+1:ℕ):ℤ) = ((y+1:ℕ):ℤ) at hxy
        omega)
    exact h
  have hps : Summable (fun i : ℕ => ‖f ((i+1:ℕ):ℤ)‖) := by simpa only [hplus] using hvs
  have hms : Summable (fun i : ℕ => ‖f (-((i:ℤ)+2))‖) := by simpa only [hminus] using hvs
  have hLp : ‖∑' i : ℕ, f ((i+1:ℕ):ℤ)‖ ≤ B/4 := by
    apply (norm_tsum_le_tsum_norm hps).trans
    simpa only [hplus] using hsum
  have hLm : ‖∑' i : ℕ, f (-((i:ℤ)+2))‖ ≤ B/4 := by
    apply (norm_tsum_le_tsum_norm hms).trans
    simpa only [hminus] using hsum
  have hmain := (norm_add_le _ _).trans (add_le_add hLp hLm)
  unfold nonprincipalLogSeries
  rw [norm_div,norm_neg,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right hmain (Nat.cast_nonneg j)).trans_eq (by
    dsimp only [B]
    ring)

#print axioms numerator_log_split_principal
#print axioms nonprincipal_log_series_bound
end OpenMathResearch.LongCycleExcedances

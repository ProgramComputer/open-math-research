import SuppressionArithmetic
import RepositoryColorAlpha
import ColorLoadRanges
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.FiniteSuppression
open Finset LongCycleExcedances
open LongCycleExcedances.ColorAnchor LongCycleExcedances.CycleProbability

private theorem list_sum_range {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem roughQ_eq_spec {b : ℕ} (hb : 0 < b) {d : ℕ → ℝ} (hd : Spec b d) (p : ℕ) :
    (roughQ b p:ℝ) = d p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rw [roughQ]
    by_cases hp : p=0
    · simp [hp,hd.zero]
    rw [if_neg hp,if_neg hb.ne']
    by_cases hsmall : p<b
    · simp [hsmall,hd.small p (Nat.pos_of_ne_zero hp) hsmall]
    rw [if_neg hsmall,List.attach_map_val,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_list_sum,List.map_map,list_sum_range]
    simp only [Function.comp_apply]
    have hsum : (∑ j ∈ range (p-b+1), (roughQ b j:ℝ)) = ∑ j ∈ range (p-b+1), d j := by
      apply sum_congr rfl
      intro j hj
      exact ih j (by have := mem_range.mp hj; omega)
    rw [hsum,←hd.recurrence p (by omega)]
    have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast hp
    field_simp

theorem roughQ_eq_original {b : ℕ} (hb : 0 < b) (p : ℕ) :
    (roughQ b p:ℝ) = originalProbability b p := by
  by_cases h : b=1
  · subst b
    have spec : Spec 1 (originalProbability 1) := by
      refine ⟨originalProbability_one 0,fun _ ha hb => by omega,?_⟩
      intro r hr
      simp only [originalProbability_one,mul_one,sum_const,card_range,nsmul_eq_mul,
        Nat.sub_add_cancel hr]
    exact roughQ_eq_spec hb spec p
  exact roughQ_eq_spec hb (originalProbability_spec (by omega)) p

theorem missQ_eq_color_load {n p j k : ℕ} (hp : 0 < p) (hj : j ≤ p) (hk : k ≤ n+1) :
    (missQ n p j k:ℝ) = ∑ i ∈ range k, colorLoad n i ((j:ℝ)/p) := by
  have hP : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  unfold missQ missNumerator
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_natCast,list_sum_range,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ n := by have := mem_range.mp hi; omega
  rw [←Nat.choose_eq_descFactorial_div_factorial]
  push_cast
  unfold colorLoad
  have hres : 1-(j:ℝ)/p = ((p-j:ℕ):ℝ)/p := by rw [Nat.cast_sub hj]; field_simp
  have hpow : (p:ℝ)^n = (p:ℝ)^i*(p:ℝ)^(n-i) := by rw [←pow_add,Nat.add_sub_of_le hle]
  rw [hres,div_pow,div_pow,hpow]
  field_simp

private theorem load_good_eq_compl {n k : ℕ} (hk : k ≤ n+1) (x : ℝ) :
    (∑ i ∈ (range (n+1)).filter ((k ≤ ·)), colorLoad n i x) =
      1 - ∑ i ∈ range k, colorLoad n i x := by
  have total := color_load_tilt n x 1
  rw [show 1*x+(1-x)=1 by ring,one_pow] at total
  simp only [one_pow,one_mul] at total
  have t := sum_filter_add_sum_filter_not (range (n+1)) (fun i => i<k)
    (fun i => colorLoad n i x)
  have first : (range (n+1)).filter (fun i => i<k) = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [first] at t
  simp only [not_lt] at t
  linarith only [t,total]

private theorem lower_rough_cast {n p k b : ℕ} (hp : 0 < p) (hk : k ≤ n+1) (hb : 0 < b) :
    (lowerQ n p k b:ℝ) =
      originalProbability b p - expectedColorMarks n p (fun j i => b≤j ∧ i<k) := by
  unfold lowerQ
  rw [if_neg hb.ne',Rat.cast_sub,roughQ_eq_original hb,Rat.cast_list_sum,List.map_map,list_sum_range]
  rw [expected_color_marks_product]
  congr 1
  have he : (range (p+1)).filter (fun j => 0<j ∧ b≤j) = Ico b (p+1) := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [he]
  symm
  rw [sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro l hl
  have hle : l+b ≤ p := by have := mem_range.mp hl; omega
  have he' : (range (n+1)).filter (fun i => i<k) = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [he',Function.comp_apply,Rat.cast_div,Rat.cast_natCast]
  rw [Nat.add_comm b l,missQ_eq_color_load hp hle hk]

private theorem upper_rough_cast {n p k b : ℕ} (hp : 0 < p) (hk : k ≤ n+1)
    (hb : 0 < b) (hbp : b ≤ p) :
    (upperQ n p k b:ℝ) =
      originalProbability b p + expectedColorMarks n p (fun j i => j < b ∧ k ≤ i) := by
  unfold upperQ
  rw [if_neg hb.ne',Rat.cast_add,roughQ_eq_original hb,Rat.cast_list_sum,List.map_map,list_sum_range]
  rw [expected_color_marks_product]
  congr 1
  have he : (range (p+1)).filter (fun j => 0<j ∧ j<b) = Ico 1 b := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [he]
  symm
  rw [sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro l hl
  have hle : l+1 ≤ p := by have := mem_range.mp hl; omega
  simp only [Function.comp_apply,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_natCast,
    load_good_eq_compl hk]
  rw [Nat.add_comm 1 l,missQ_eq_color_load hp hle hk]

theorem lowerQ_le_acceptance {n p k b : ℕ} (hp : 0 < p) (hk : k ≤ n) :
    (lowerQ n p k b:ℝ) ≤ realCount n p k/(p:ℝ)^n := by
  by_cases hb : b=0
  · simp only [lowerQ,hb,if_true,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    exact realCount_at_least_single_cycle hp hk
  have hb0 := Nat.pos_of_ne_zero hb
  rw [lower_rough_cast hp (by omega) hb0]
  have bound := (actual_color_probability_comparison n p k b hp).1
  rw [baselinePairs_probability hp,accepted_probability_eq_realCount] at bound
  exact bound

theorem acceptance_le_upperQ_rough {n p k b : ℕ} (hp : 0 < p) (hk : k ≤ n)
    (hb : 0 < b) (hbp : b ≤ p) :
    realCount n p k/(p:ℝ)^n ≤ (upperQ n p k b:ℝ) := by
  rw [upper_rough_cast hp (by omega) hb hbp]
  have bound := (actual_color_probability_comparison n p k b hp).2
  rw [baselinePairs_probability hp,accepted_probability_eq_realCount] at bound
  exact bound

theorem expLowerQ_le_exp (n q : ℕ) : (expLowerQ n q:ℝ) ≤ Real.exp ((n:ℝ)/(q:ℝ)^2) := by
  unfold expLowerQ
  rw [Rat.cast_list_sum,List.map_map,list_sum_range]
  simp only [Function.comp_apply]
  push_cast
  exact Real.sum_le_exp_of_nonneg (x := (n:ℝ)/(q:ℝ)^2) (by positivity) 21

theorem fallback_threshold_real {h n : ℕ} (hh : 0 < h) (hH : h ≤ 11) (hn : fallbackStart h ≤ n) :
    750*((h:ℝ)+1)/h < Real.exp ((n:ℝ)/((h:ℝ)+1)^2) := by
  have hcast :
      (750:ℝ)*((h:ℝ)+1)/h < (expLowerQ (fallbackStart h) (h+1):ℝ) := by
    have raw := fallback_exp_lower hh hH
    have hc := (Rat.cast_lt (K := ℝ)).mpr raw
    push_cast at hc
    exact hc
  apply hcast.trans_le
  apply (expLowerQ_le_exp _ _).trans
  push_cast
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity))

#print axioms lowerQ_le_acceptance
#print axioms acceptance_le_upperQ_rough
#print axioms fallback_threshold_real
end OpenMathResearch.FiniteSuppression

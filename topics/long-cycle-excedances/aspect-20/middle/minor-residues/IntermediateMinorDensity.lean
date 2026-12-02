import IntermediateMinorArithmetic
import GammaPeak
import IntermediateBinomialPeak
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.IntermediateMinorPoles
open Finset Real LongCycleExcedances

open private scaled_factorial remainder_ge from IntermediateBinomialPeak

private theorem poisson_peak_stirling {m : ℕ} (hm : 0 < m) :
    poissonTerm m m ≤ 2/(5*sqrt (m:ℝ)) := by
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hr : 0 < sqrt (m:ℝ) := sqrt_pos.mpr hmR
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (remainder_ge hm) hr.le) (pow_nonneg hmR.le m)
  rw [←scaled_factorial hm] at hmul
  have hexp : exp (m:ℝ) = (exp 1)^m := by simp
  have h0 : (0:ℝ) < (5/2)*sqrt (m:ℝ)*(m:ℝ)^m := by positivity
  unfold poissonTerm
  rw [exp_neg,hexp]
  calc
    _ = (m:ℝ)^m/((m.factorial:ℝ)*(exp 1)^m) := by
      simp only [inv_mul_eq_div,div_div,mul_comm ((exp 1)^m)]
    _ ≤ (m:ℝ)^m/((5/2)*sqrt (m:ℝ)*(m:ℝ)^m) :=
      div_le_div_of_nonneg_left (pow_nonneg hmR.le m) h0 hmul
    _ = _ := by field_simp

private theorem poisson_geom_mesh (m : ℕ) {x z : ℝ} (hx : 0 ≤ x)
    (hz : 0 < z) (hdecay : z ≤ x/2-(7/10)*(m:ℝ)) :
    (∑' i : ℕ, poissonTerm m (x*(i+1:ℕ))) ≤ 1/(exp z-1) := by
  let f (i : ℕ) := poissonTerm m (x*(i+1:ℕ))
  let q := exp (-z)
  have hq₀ : 0 ≤ q := (exp_pos _).le
  have hq₁ : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hz)
  have hfreq (i : ℕ) : f i ≤ q^(i+1) := by
    let a : ℕ := i+1
    let u : ℝ := (a:ℝ)*x
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have ha : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by dsimp [a]; omega)
    have htwo : (2:ℝ) ≤ exp (7/10) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show (0:ℝ)≤7/10 by norm_num) 4)
      norm_num [sum_range_succ,Nat.factorial]
    have hsingle : u^m/(m.factorial:ℝ) ≤ expPrefix m u :=
      single_le_sum (f := fun j : ℕ => u^j/(j.factorial:ℝ))
        (fun j _ => by positivity) (self_mem_range_succ m)
    have hpow : (2:ℝ)^m ≤ exp ((m:ℝ)*(7/10)) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) htwo m
    have h := (hsingle.trans (expPrefix_half_bound m hu)).trans
      (mul_le_mul_of_nonneg_right hpow (exp_pos _).le)
    rw [←exp_add] at h
    have hm := mul_le_mul_of_nonneg_left h (exp_pos (-u)).le
    rw [←exp_add] at hm
    have harg : -u+((m:ℝ)*(7/10)+u/2) ≤ (a:ℝ)*(-z) := by
      have h₁ := mul_le_mul_of_nonneg_left hdecay (Nat.cast_nonneg (α := ℝ) a)
      have h₂ := mul_le_mul_of_nonneg_right ha (show (0:ℝ) ≤ (7/10)*(m:ℝ) by positivity)
      dsimp only [u]
      nlinarith only [h₁,h₂]
    have huF : f i = exp (-u)*(u^m/(m.factorial:ℝ)) := by
      simp only [f,poissonTerm,u,a,mul_comm x,mul_div_assoc]
    rw [huF,←exp_nat_mul]
    exact hm.trans (exp_le_exp.mpr harg)
  have hgeo : Summable (fun i : ℕ => q^(i+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq₀ hq₁)
  have hsum := (hgeo.of_nonneg_of_le (fun i => show 0 ≤ f i by dsimp [f,poissonTerm]; positivity) hfreq).tsum_le_tsum hfreq hgeo
  have heq : (∑' i : ℕ, q^(i+1)) = 1/(exp z-1) := by
    simp only [pow_succ,tsum_mul_right,tsum_geometric_of_lt_one hq₀ hq₁]
    dsimp only [q]
    have h₁ : exp z ≠ 0 := (exp_pos _).ne'
    have h₂ : exp z-1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr hz)).ne'
    rw [exp_neg]
    field_simp
  exact hsum.trans_eq heq

private theorem list_sum_range {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem taylor_real (q : ℚ) :
    (Box.taylor q:ℝ) = ∑ i ∈ range 10, (q:ℝ)^(i+1)/((i+1).factorial:ℝ) := by
  unfold Box.taylor
  rw [Rat.cast_list_sum,List.map_map,list_sum_range]
  simp only [Function.comp_apply]
  push_cast
  rfl

private theorem taylor_real_bounds {q : ℚ} (hq : 0 < (q:ℝ)) :
    0 < (Box.taylor q:ℝ) ∧ (Box.taylor q:ℝ) ≤ exp (q:ℝ)-1 := by
  rw [taylor_real]
  constructor
  · exact sum_pos (fun i _ => div_pos (pow_pos hq _) (by positivity)) ⟨0,mem_range.mpr (by decide)⟩
  · have h := Real.sum_le_exp_of_nonneg hq.le 11
    rw [show (11:ℕ)=10+1 by decide,Finset.sum_range_succ'] at h
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at h
    linarith only [h]

/-- A rectangle bounds the gamma mesh by the smaller of its Stirling and
geometric-tail estimates. -/
theorem gamma_mesh_le_box_density {b : Box} {k : ℕ} {s : ℝ}
    (hb : b.Admissible) (hbox : b.Contains k s) :
    (∑' i : ℕ, poissonTerm (k-1) (s*(i+1:ℕ))) ≤ (b.density:ℝ) := by
  obtain ⟨hK₀,_,_,hs₀,_,_⟩ := hb
  obtain ⟨hkl,hkK,hsl,_⟩ := hbox
  have hsL : (0:ℝ) < b.lo := Nat.cast_pos.mpr (by omega)
  have hs : 0 < s := hsL.trans_le hsl
  have hmK : 0 < b.kLo-1 := by omega
  have hrK : (0:ℝ) < (b.kLo-1).sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hmK)
  have hr : ((b.kLo-1).sqrt:ℝ) ≤ sqrt ((k-1:ℕ):ℝ) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    exact_mod_cast (Nat.sqrt_le' (b.kLo-1)).trans (show b.kLo-1 ≤ k-1 by omega)
  have hmesh : (∑' i : ℕ, poissonTerm (k-1) (s*(i+1:ℕ))) ≤ (b.mesh:ℝ) := by
    unfold Box.mesh
    push_cast
    have h := gamma_mesh_peak (show 1 ≤ k-1 by omega) hs
    simp only [Nat.cast_add_one] at h
    apply h.trans
    exact add_le_add (one_div_le_one_div_of_le hsL hsl)
      ((poisson_peak_stirling (show 0 < k-1 by omega)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hr (by norm_num))))
  unfold Box.density
  split_ifs with hdecay
  · rw [Rat.cast_min]
    apply le_min hmesh
    have hd : 0 < (b.decay:ℝ) := (Rat.cast_pos (K := ℝ)).mpr hdecay
    have hc : (b.decay:ℝ) ≤ s/2-(7/10)*((k-1:ℕ):ℝ) := by
      unfold Box.decay
      push_cast
      have hh : ((k-1:ℕ):ℝ) ≤ ((b.kHi-1:ℕ):ℝ) := by exact_mod_cast (show k-1 ≤ b.kHi-1 by omega)
      linarith only [hsl,hh]
    obtain ⟨ht₀,ht⟩ := taylor_real_bounds hd
    apply (poisson_geom_mesh (k-1) hs.le hd hc).trans
    rw [Rat.cast_div,Rat.cast_one]
    exact one_div_le_one_div_of_le ht₀ ht
  · exact hmesh

#print axioms gamma_mesh_le_box_density
end OpenMathResearch.IntermediateMinorPoles

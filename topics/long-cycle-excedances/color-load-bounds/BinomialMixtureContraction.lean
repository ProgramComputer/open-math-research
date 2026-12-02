import BinomialColorLoad
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset

/-- A finite mixture of binomial masses. The weights need not sum to one. -/
def binomialMixture {ι : Type*} (s : Finset ι) (x w : ι → ℝ) (n d : ℕ) : ℝ :=
  ∑ i ∈ s, w i * colorLoad n d (x i)

private def successMass {ι : Type*} (s : Finset ι) (x w : ι → ℝ) (n d : ℕ) : ℝ :=
  ∑ i ∈ s, x i * (w i * colorLoad n d (x i))

private theorem successMass_bounds {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 1) (n d : ℕ) :
    0 ≤ successMass s x w n d ∧ successMass s x w n d ≤ binomialMixture s x w n d := by
  constructor
  · exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (hx i hi).1 (mul_nonneg (hw i hi) (color_load_nonneg n d (hx i hi).1 (hx i hi).2))
  · exact Finset.sum_le_sum fun i hi =>
      mul_le_of_le_one_left (mul_nonneg (hw i hi) (color_load_nonneg n d (hx i hi).1 (hx i hi).2)) (hx i hi).2

/-- Cross multiplication expresses the monotonicity of the predictive
success probability, including ranks of zero mass. -/
private theorem adjacent_success_mass {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 1)
    {n d : ℕ} (hd : d < n) :
    successMass s x w n d * binomialMixture s x w n (d+1) ≤
      successMass s x w n (d+1) * binomialMixture s x w n d := by
  let c (i : ι) := w i * x i^d * (1-x i)^(n-(d+1))
  let S := ∑ i ∈ s, c i
  let A := ∑ i ∈ s, c i * x i
  let B := ∑ i ∈ s, c i * (x i)^2
  have hc (i : ι) (hi : i ∈ s) : 0 ≤ c i :=
    mul_nonneg (mul_nonneg (hw i hi) (pow_nonneg (hx i hi).1 _))
      (pow_nonneg (sub_nonneg.mpr (hx i hi).2) _)
  have hcs : A^2 ≤ S*B := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hc
      (fun i hi => mul_nonneg (hc i hi) (sq_nonneg _))
    intro i _
    exact le_of_eq (by ring)
  have he : n-d=(n-(d+1))+1 := by omega
  have hM₀ : binomialMixture s x w n d = (n.choose d:ℝ)*(S-A) := by
    dsimp only [binomialMixture,S,A]
    rw [←Finset.sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold colorLoad
    rw [he,pow_succ]
    dsimp only [c]
    ring
  have hM₁ : binomialMixture s x w n (d+1) = (n.choose (d+1):ℝ)*A := by
    dsimp only [binomialMixture,A]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold colorLoad
    rw [pow_succ]
    dsimp only [c]
    ring
  have hA₀ : successMass s x w n d = (n.choose d:ℝ)*(A-B) := by
    dsimp only [successMass,A,B]
    rw [←Finset.sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold colorLoad
    rw [he,pow_succ]
    dsimp only [c]
    ring
  have hA₁ : successMass s x w n (d+1) = (n.choose (d+1):ℝ)*B := by
    dsimp only [successMass,B]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold colorLoad
    rw [pow_succ]
    dsimp only [c]
    ring
  rw [hM₀,hM₁,hA₀,hA₁]
  have hstep : (A-B)*A ≤ B*(S-A) := by nlinarith only [hcs]
  have hscale := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (n.choose d:ℝ)*(n.choose (d+1):ℝ))
  linarith only [hscale]

private theorem color_load_next_interior {n d : ℕ} (hd : d < n) (z : ℝ) :
    colorLoad (n+1) (d+1) z = colorLoad n (d+1) z - z*colorLoad n (d+1) z + z*colorLoad n d z := by
  have he : n-d=(n-(d+1))+1 := by omega
  unfold colorLoad
  rw [Nat.choose_succ_succ',Nat.cast_add,show n+1-(d+1)=n-(d+1)+1 by omega,he]
  repeat rw [pow_succ]
  ring

private theorem mixture_next_interior {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    {n d : ℕ} (hd : d < n) :
    binomialMixture s x w (n+1) (d+1) =
      binomialMixture s x w n (d+1) - successMass s x w n (d+1) + successMass s x w n d := by
  unfold binomialMixture successMass
  rw [←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [color_load_next_interior hd]
  ring

private theorem two_rank_transfer {u v a b : ℝ} (hau : a ≤ u)
    (hb : 0 ≤ b) (cross : a*v ≤ b*u) :
    v-b+a ≤ max u v := by
  by_cases huv : u ≤ v
  · rw [max_eq_right huv]
    by_cases hv : 0 < v
    · have h := cross.trans (mul_le_mul_of_nonneg_left huv hb)
      have hab : a ≤ b := (mul_le_mul_iff_left₀ hv).mp h
      linarith only [hab]
    · linarith only [hv,hau,hb,huv]
  · have hvu := le_of_not_ge huv
    rw [max_eq_left hvu]
    by_cases hu : 0 < u
    · apply (mul_le_mul_iff_left₀ hu).mp
      have ha' := mul_le_mul_of_nonneg_right hau (sub_nonneg.mpr hvu)
      nlinarith only [ha',cross]
    · linarith only [hu,hau,hb,hvu]

/-- A uniform cap for the masses in one row persists in the next row. -/
theorem binomial_mixture_peak_step {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 1)
    {n : ℕ} {M : ℝ} (hM : ∀ d ≤ n, binomialMixture s x w n d ≤ M) :
    ∀ d ≤ n+1, binomialMixture s x w (n+1) d ≤ M := by
  intro d hd
  rcases d with _ | d
  · apply le_trans _ (hM 0 (by omega))
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    simp only [colorLoad,pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr (hx i hi).2) _) (by linarith only [(hx i hi).1])
  · by_cases hd' : d < n
    · rw [mixture_next_interior s x w hd']
      have hau := (successMass_bounds s x w hw hx n d).2
      have hb := (successMass_bounds s x w hw hx n (d+1)).1
      exact (two_rank_transfer hau hb (adjacent_success_mass s x w hw hx hd')).trans
        (max_le (hM d hd'.le) (hM (d+1) hd'))
    · have he : d=n := by omega
      subst d
      apply le_trans _ (hM n le_rfl)
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      simp only [colorLoad,Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (hx i hi).1 _) (hx i hi).2

/-- Peak contraction across any later binomial row, with arbitrary finite
nonnegative mixture weights and parameters in the closed unit interval. -/
theorem binomial_mixture_peak_nonincrease {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 1)
    {m n : ℕ} (hmn : m ≤ n) {M : ℝ} (hM : ∀ d ≤ m, binomialMixture s x w m d ≤ M) :
    ∀ d ≤ n, binomialMixture s x w n d ≤ M := by
  induction n, hmn using Nat.le_induction with
  | base => exact hM
  | succ n _ ih => exact binomial_mixture_peak_step s x w hw hx ih

#print axioms binomial_mixture_peak_step
#print axioms binomial_mixture_peak_nonincrease
end OpenMathResearch.LongCycleExcedances

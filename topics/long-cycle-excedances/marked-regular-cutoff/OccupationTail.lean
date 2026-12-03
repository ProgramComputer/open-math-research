import OccupationKernel
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real

def occupationTailWeight (e : ℕ) (c p : ℝ) : ℝ := ((1+c*(p^2-1))^e)⁻¹

/-- The odd tail begins at 33. The cubic majorant is valid also for
the lower Bernoulli exponents used at small minimum cycle lengths. -/
theorem occupation_tail_term {e : ℕ} (he : 3 ≤ e) {c : ℝ} (hc : 0 ≤ c)
    (guard : 1 ≤ c*(33^2+1)) (i : ℕ) :
    let p := 33+2*(i:ℝ)
    p*occupationTailWeight e c p ≤ (33^3*occupationTailWeight e c 33)*
      (1/((i:ℝ)+1)-1/((i:ℝ)+2)) := by
  let p := 33+2*(i:ℝ)
  have hi := Nat.cast_nonneg (α:=ℝ) i
  have hp : 33 ≤ p := by dsimp [p]; linarith
  have hp₀ : 0 < p := by linarith
  have hpp : (33:ℝ)^2 ≤ p^2 := pow_le_pow_left₀ (by norm_num) hp 2
  have hden : 0 < 1+c*(p^2-1) := by nlinarith only [mul_nonneg hc (by linarith : 0 ≤ p^2-1)]
  have hbase : 0 < 1+c*((33:ℝ)^2-1) := by nlinarith only [hc]
  have hcap : 0 ≤ c*33*p+c-1 := by
    have h := mul_le_mul_of_nonneg_left hp (mul_nonneg hc (by norm_num : 0 ≤ (33:ℝ)))
    linarith only [h,guard]
  have hrat : (1+c*(p^2-1))⁻¹ ≤ (1+c*(33^2-1))⁻¹*(33/p) := by
    rw [←one_div,←one_div,div_mul_div_comm,one_mul]
    apply (div_le_div_iff₀ hden (mul_pos hbase hp₀)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hcap]
  have hz : 0 ≤ 33/p := by positivity
  have hone : 33/p ≤ 1 := (div_le_one hp₀).mpr hp
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hden.le) hrat e
  rw [mul_pow,inv_pow,inv_pow] at hpow
  have hdrop : (33/p)^e ≤ (33/p)^3 := pow_le_pow_of_le_one hz hone he
  have hsum : (1:ℝ)/p^2 ≤ 1/((i:ℝ)+1)-1/((i:ℝ)+2) := by
    rw [show 1/((i:ℝ)+1)-1/((i:ℝ)+2) = 1/(((i:ℝ)+1)*((i:ℝ)+2)) by field_simp; ring]
    apply one_div_le_one_div_of_le (by positivity)
    dsimp only [p]
    nlinarith only [hi,sq_nonneg (i:ℝ)]
  have hw : 0 ≤ occupationTailWeight e c 33 := inv_nonneg.mpr (pow_nonneg hbase.le _)
  change p*occupationTailWeight e c p ≤ _
  calc
    _ ≤ p*(occupationTailWeight e c 33*(33/p)^3) :=
      mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hdrop hw)) hp₀.le
    _ = (33^3*occupationTailWeight e c 33)*(1/p^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hw)

private theorem finite_tail_limb (A : Finset ℤ) (toIndex : ℤ → ℕ) (f : ℤ → ℝ) (g : ℕ → ℝ)
    (cap : ℝ) (hinj : Set.InjOn toIndex A) (hcomp : ∀ q ∈ A, f q ≤ g (toIndex q))
    (hg : ∀ i, 0 ≤ g i) (hprefix : ∀ N, (∑ i ∈ range N,g i) ≤ cap) :
    ∑ q ∈ A, f q ≤ cap := by
  classical
  let B := A.image toIndex
  have hs : B ⊆ range (B.sup id+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  apply (sum_le_sum hcomp).trans
  rw [←sum_image hinj]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hg i)).trans (hprefix _)

/-- Two finite sets of signed odd indices are covered by the same telescoping
tail; holes in a finite pole window require no limiting argument. -/
theorem occupation_signed_tail {e : ℕ} (he : 3 ≤ e) {c : ℝ} (hc : 0 ≤ c)
    (guard : 1 ≤ c*(33^2+1)) (A : Finset ℤ)
    (hA : ∀ q ∈ A, q < -16 ∨ 16 ≤ q) :
    (∑ q ∈ A, |primitiveOddNumber q| * occupationTailWeight e c (primitiveOddNumber q)) ≤
      2*33^3*occupationTailWeight e c 33 := by
  classical
  let f (q : ℤ) := |primitiveOddNumber q| * occupationTailWeight e c (primitiveOddNumber q)
  let g (i : ℕ) := (33+2*(i:ℝ))*occupationTailWeight e c (33+2*(i:ℝ))
  let U := 33^3*occupationTailWeight e c 33
  have hU : 0 ≤ U := by dsimp [U,occupationTailWeight]; positivity
  have hg (i : ℕ) : 0 ≤ g i := by
    dsimp only [g,occupationTailWeight]
    have h₁ : (1:ℝ) ≤ 33+2*(i:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h₁ 2
    have : 0 ≤ (33+2*(i:ℝ))^2-1 := sub_nonneg.mpr (by simpa only [one_pow] using h₂)
    positivity
  have pref (N : ℕ) : ∑ i ∈ range N, g i ≤ U := by
    have tel (n : ℕ) : (∑ i ∈ range n, (1/((i:ℝ)+1)-1/((i:ℝ)+2))) = 1-1/((n:ℝ)+1) := by
      induction n with
      | zero => norm_num
      | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
    apply (sum_le_sum (fun i (_ : i ∈ range N) => occupation_tail_term he hc guard i)).trans
    change (∑ i ∈ range N, U*_) ≤ U
    rw [←mul_sum,tel]
    exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) hU).trans_eq (mul_one _)
  let L := A.filter (fun q => q < -16)
  let H := A.filter (fun q => 16 ≤ q)
  have hpart : A=L∪H := by
    ext q
    simp only [L,H,mem_filter,mem_union]
    constructor
    · intro h
      rcases hA q h with e | e
      · exact Or.inl ⟨h,e⟩
      · exact Or.inr ⟨h,e⟩
    · rintro (h|h) <;> exact h.1
  have hdis : Disjoint L H := disjoint_left.mpr (fun q h h' => by
    have := (mem_filter.mp h).2; have := (mem_filter.mp h').2; omega)
  have upper : ∑ q ∈ H,f q ≤ U := by
    apply finite_tail_limb H (fun q => (q-16).toNat) f g U _ _ hg pref
    · intro q h r h' eq
      dsimp only at eq
      have := (mem_filter.mp h).2; have := (mem_filter.mp h').2
      omega
    · intro q h
      have hq := (mem_filter.mp h).2
      have hx : (((q-16).toNat:ℕ):ℝ)=(q:ℝ)-16 := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ q-16)
      have eq : primitiveOddNumber q=33+2*(((q-16).toNat:ℕ):ℝ) := by rw [hx]; unfold primitiveOddNumber; ring
      simp only [f,g,eq,abs_of_nonneg (by positivity : 0 ≤ 33+2*(((q-16).toNat:ℕ):ℝ)),le_refl]
  have lower : ∑ q ∈ L,f q ≤ U := by
    apply finite_tail_limb L (fun q => (-q-17).toNat) f g U _ _ hg pref
    · intro q h r h' eq
      dsimp only at eq
      have := (mem_filter.mp h).2; have := (mem_filter.mp h').2
      omega
    · intro q h
      have hq := (mem_filter.mp h).2
      have hx : (((-q-17).toNat:ℕ):ℝ)=-(q:ℝ)-17 := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -q-17)
      have eq : primitiveOddNumber q= -(33+2*(((-q-17).toNat:ℕ):ℝ)) := by rw [hx]; unfold primitiveOddNumber; ring
      simp only [f,g,eq,abs_neg,occupationTailWeight,neg_sq,
        abs_of_nonneg (by positivity : 0 ≤ 33+2*(((-q-17).toNat:ℕ):ℝ)),le_refl]
  change (∑ q ∈ A,f q) ≤ _
  rw [hpart,sum_union hdis]
  exact (add_le_add lower upper).trans_eq (by dsimp only [U]; ring)

#print axioms occupation_tail_term
#print axioms occupation_signed_tail
end OpenMathResearch.LongCycleExcedances

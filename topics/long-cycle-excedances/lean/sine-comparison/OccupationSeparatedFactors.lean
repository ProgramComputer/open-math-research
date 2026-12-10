import BinProductMajorant

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Polynomial

private theorem bounded_product_coeff {A B U V : ℝ[X]} {N n : ℕ} (hn : n ≤ N)
    (hA : ∀ j ≤ N, 0 ≤ A.coeff j) (hB : ∀ j ≤ N, 0 ≤ B.coeff j)
    (hU : ∀ j ≤ N, A.coeff j ≤ U.coeff j) (hV : ∀ j ≤ N, B.coeff j ≤ V.coeff j) :
    (A*B).coeff n ≤ (U*V).coeff n := by
  rw [coeff_mul,coeff_mul]
  apply sum_le_sum
  intro d hd
  have hs := mem_antidiagonal.mp hd
  have h₁ : d.1 ≤ N := by omega
  have h₂ : d.2 ≤ N := by omega
  exact mul_le_mul (hU d.1 h₁) (hV d.2 h₂) (hB d.2 h₂) ((hA d.1 h₁).trans (hU d.1 h₁))

private theorem separated_multiple_identity (P L U V : ℝ[X]) :
    P*(1+U)*(1+V)-1-(L+U+V) = (P-1-L)+(U+V)*(P-1)+(U*V)*P := by
  ring

/-- Two selected factors keep their individual bin polynomials. The
rounded exponential recurrence applies to the other factors. Both the
full and strictly multiple parts retain explicit coefficient bounds. -/
theorem bin_two_separated_product_bounds {ι : Type*} (T : Finset ι) (p : ι → ℝ[X])
    (hp : ∀ i ∈ T, ∀ j, 0 ≤ (p i).coeff j) (hz : ∀ i ∈ T, (p i).coeff 0=0)
    (L Q U V U' V' : ℝ[X]) (N : ℕ) (hl0 : L.coeff 0=0) (hq0 : Q.coeff 0=1)
    (hL : ∀ j ≤ N, (binLinear T p).coeff j ≤ L.coeff j)
    (hQ : ∀ j < N, (derivative L*Q).coeff j ≤ (derivative Q).coeff j)
    (hU0 : ∀ j ≤ N, 0 ≤ U.coeff j) (hV0 : ∀ j ≤ N, 0 ≤ V.coeff j)
    (hU : ∀ j ≤ N, U.coeff j ≤ U'.coeff j) (hV : ∀ j ≤ N, V.coeff j ≤ V'.coeff j) :
    let P := binFull T p
    let input := P*(1+U)*(1+V)
    let bound := Q*(1+U')*(1+V')
    ∀ n ≤ N, input.coeff n ≤ bound.coeff n ∧
      (input-1-(binLinear T p+U+V)).coeff n ≤ (bound-1-(L+U'+V')).coeff n := by
  dsimp only
  let P := binFull T p
  have hP := bin_rounded_product_bounds T p hp hz L Q N hl0 hq0 hL hQ
  have hsub0 (j : ℕ) : 0 ≤ (P-1).coeff j := bin_full_nonconstant_nonnegative T p hp j
  have hP0 (j : ℕ) : 0 ≤ P.coeff j := by
    have h := hsub0 j
    rw [coeff_sub] at h
    have hone : 0 ≤ (1:ℝ[X]).coeff j := by
      rw [coeff_one]
      split <;> norm_num
    linarith only [h,hone]
  have hsub (j : ℕ) (hj : j ≤ N) : (P-1).coeff j ≤ (Q-1).coeff j := by
    simp only [coeff_sub]
    exact sub_le_sub_right (hP j hj).1 _
  have hsum0 (j : ℕ) (hj : j ≤ N) : 0 ≤ (U+V).coeff j := by
    rw [coeff_add]
    exact add_nonneg (hU0 j hj) (hV0 j hj)
  have hsum (j : ℕ) (hj : j ≤ N) : (U+V).coeff j ≤ (U'+V').coeff j := by
    simp only [coeff_add]
    exact add_le_add (hU j hj) (hV j hj)
  have hprod0 (j : ℕ) (hj : j ≤ N) : 0 ≤ (U*V).coeff j := by
    rw [coeff_mul]
    apply sum_nonneg
    intro d hd
    have hs := mem_antidiagonal.mp hd
    exact mul_nonneg (hU0 d.1 (by omega)) (hV0 d.2 (by omega))
  intro n hn
  let input := P*(1+U)*(1+V)
  let bound := Q*(1+U')*(1+V')
  have hcross := bounded_product_coeff hn hsum0 (fun j _ => hsub0 j) hsum hsub
  have hpair := bounded_product_coeff hn hprod0 (fun j _ => hP0 j)
    (fun j hj => bounded_product_coeff hj hU0 hV0 hU hV) (fun j hj => (hP j hj).1)
  have hmulti : (input-1-(binLinear T p+U+V)).coeff n ≤ (bound-1-(L+U'+V')).coeff n := by
    dsimp only [input,bound]
    rw [separated_multiple_identity, separated_multiple_identity]
    simp only [coeff_add]
    exact add_le_add (add_le_add (hP n hn).2 hcross) hpair
  refine ⟨?_,hmulti⟩
  simp only [coeff_sub,coeff_add] at hmulti
  change input.coeff n ≤ bound.coeff n
  linarith only [hmulti, hL n hn, hU n hn, hV n hn]

#print axioms bin_two_separated_product_bounds
end OpenMathResearch.LongCycleExcedances

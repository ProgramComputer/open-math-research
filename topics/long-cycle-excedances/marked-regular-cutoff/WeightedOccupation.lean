import WeightedMarkedBins
import CenteredMarkedProduct
import BinIntegerCertificate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Polynomial

/-- An integer certificate for the entire weighted mass of a finite product.
The cost is needed only at jointly supported total degrees and bin indices.
Beyond the cutoff the actual weight can vanish even when the product does not. -/
theorem weighted_occupation_bins {ι : Type*} (S : Finset ι) {k N G M : ℕ}
    (hk : 0 < k) (hG : 0 < G) (F : ι → PowerSeries ℂ)
    (hF : ∀ j ∈ S, ∀ d < k, PowerSeries.coeff d (F j)=0)
    (w B : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) (hb : ∀ b, 0 ≤ B b)
    (hgeom : ∀ b t, t ≤ N → 4*t ≤ k*b → k*b ≤ 5*t →
      w t ≤ if b ≤ M then B b else 0)
    (l c : ℕ → ℕ) (hl : l 0=0) (hc : c 0=G)
    (hz : ∀ j ∈ S, (forgetDegree (markDegreeBin k N (fun d => ‖PowerSeries.coeff d (F j)‖))).coeff 0=0)
    (hL : ∀ b ≤ M, (binLinear S
        (fun j => forgetDegree (markDegreeBin k N (fun d => ‖PowerSeries.coeff d (F j)‖)))).coeff b ≤
        (l b:ℝ)/G)
    (hrec : ∀ m < M, ∑ ij ∈ antidiagonal m, (ij.1+1)*l (ij.1+1)*c ij.2 ≤
        (m+1)*c (m+1)*G) :
    (∑ t ∈ range (N+1), w t*‖PowerSeries.coeff t (∏ j ∈ S, (1+F j))‖) ≤
      ∑ b ∈ range (M+1), B b*((c b:ℝ)/G) := by
  classical
  let P := markedAbsoluteProduct S k N F
  let p (j : ι) := forgetDegree (markDegreeBin k N (fun d => ‖PowerSeries.coeff d (F j)‖))
  let v (b : ℕ) := if b ≤ M then B b else 0
  have hp := marked_product_geometry S hk N
    (fun j d => ‖PowerSeries.coeff d (F j)‖) (fun _ _ _ => norm_nonneg _)
  have hv (b : ℕ) : 0 ≤ v b := by dsimp only [v]; split <;> simp [hb]
  have hdom (t : ℕ) (ht : t ≤ N) := marked_product_dominates S k N F hF ht
  have hcost := weighted_marked_cost P N w v hp.1 hv (fun b t ht hbt =>
    hgeom b t ht (hp.2 b t hbt).1 (hp.2 b t hbt).2)
  have hpnn (j : ι) (_ : j ∈ S) (b : ℕ) : 0 ≤ (p j).coeff b := by
    dsimp only [p]
    rw [coeff_forgetDegree_markDegreeBin]
    exact sum_nonneg (fun d _ => by split <;> positivity)
  have hid : forgetDegree P = binFull S p := by
    dsimp only [P,markedAbsoluteProduct,p]
    simp [binFull,forgetDegree]
  have hcoef (b : ℕ) (hbm : b ≤ M) : (forgetDegree P).coeff b ≤ (c b:ℝ)/G := by
    rw [hid]
    by_cases he : b=0
    · subst b
      rw [hc,div_self (by exact_mod_cast hG.ne')]
      change (∏ j ∈ S, (1+p j)).coeff 0 ≤ 1
      have hz' : (∏ j ∈ S, (1+p j)).coeff 0=1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_prod]
        apply prod_eq_one
        intro j hj
        rw [eval_add,eval_one,←coeff_zero_eq_eval_zero,show (p j).coeff 0=0 from hz j hj,add_zero]
      exact hz'.le
    · exact (bin_integer_multiple_bound S p hpnn hz hG l c hl hc hL hrec (by omega) hbm).1
  calc
    _ ≤ ∑ t ∈ range (N+1), w t*(P.eval 1).coeff t :=
      sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left
        (hdom t (by have := mem_range.mp ht; omega)) (hw t))
    _ ≤ _ := hcost
    _ ≤ ∑ b ∈ range (P.natDegree+1), if b ≤ M then B b*((c b:ℝ)/G) else 0 := by
      apply sum_le_sum
      intro b _
      by_cases hbM : b ≤ M
      · simp only [v,if_pos hbM]
        exact mul_le_mul_of_nonneg_left (hcoef b hbM) (hb b)
      · simp [v,hbM]
    _ ≤ ∑ b ∈ range (M+1), B b*((c b:ℝ)/G) := by
      rw [←sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun b _ _ => mul_nonneg (hb b) (by positivity))
      intro b h
      exact mem_range.mpr (by have := (mem_filter.mp h).2; omega)

#print axioms weighted_occupation_bins
end OpenMathResearch.LongCycleExcedances

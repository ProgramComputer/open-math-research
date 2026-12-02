import DegreeSensitiveMark
import AtomDegree
import CenteredMarkedProduct
import LiteralPrincipalTilt
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Polynomial CycleProbability
open scoped PowerSeries
open private eval_mark_degree from MarkedCoefficientComparison

/-- The forced degree of a regular factor remains available after the other
poles are summed. Its mass is zero at and below the isolated atom. -/
theorem original_marked_residual_mass {k N n : ℕ} (hk : 2 ≤ k) (hn : n ≤ N)
    {d : ℕ → ℝ} (hd : Spec k d) (S : Finset ℤ) (a : ℤ) (C z : ℝ) :
    let f := occupiedPrimitive k C z a
    ‖PowerSeries.coeff n ((∏ q ∈ S, (1+f q))-(∏ q ∈ S, cutoffAtomFactor k (f q)))‖ ≤
      ∑ q ∈ S, ∑ t ∈ range (n+1),
        (if k < n-t then ‖PowerSeries.coeff (n-t) (f q)‖ else 0)*
          ((markedAbsoluteProduct (S.erase q) k N f).eval 1).coeff t := by
  let f := occupiedPrimitive k C z a
  let p (q : ℤ) := (1+(markDegreeBin k N (fun s => ‖PowerSeries.coeff s (f q)‖)).eval 1 : ℝ[X])
  let v (q : ℤ) (s : ℕ) := if k < s then ‖PowerSeries.coeff s (f q)‖ else 0
  let r (q : ℤ) := (markDegreeBin k N (v q)).eval 1
  have hlow (q : ℤ) (s : ℕ) (hs : s < k) : PowerSeries.coeff s (f q)=0 :=
    occupied_primitive_below hd (by omega) hs C z a q
  have hpoly (q : ℤ) {t : ℕ} (ht : t ≤ N) :
      (p q).coeff t = (if t=0 then 1 else 0) + ‖PowerSeries.coeff t (f q)‖ := by
    dsimp only [p]
    rw [coeff_add,coeff_one,eval_mark_degree]
    by_cases h : k ≤ t
    · simp [h,ht,mem_Icc]
    · simp [h,mem_Icc,hlow q t (lt_of_not_ge h)]
  have hreg (q : ℤ) {t : ℕ} (ht : t ≤ N) : (r q).coeff t = v q t := by
    dsimp only [r]
    rw [eval_mark_degree]
    by_cases h : k ≤ t
    · simp [h,ht,mem_Icc]
    · simp [h,mem_Icc,v,show ¬ k < t by omega]
  have hmark := degree_sensitive_mark S N (fun q => 1+f q) (fun q => cutoffAtomFactor k (f q))
    p r (by
      intro q _ t ht
      rw [hpoly q ht,map_add]
      apply (norm_add_le ..).trans_eq
      simp only [PowerSeries.coeff_one]
      split <;> simp)
    (by
      intro q _ t ht
      rw [hpoly q ht,cutoffAtomFactor,map_add,PowerSeries.coeff_monomial,PowerSeries.coeff_one]
      by_cases he : t=k
      · subst t
        simp [show k ≠ 0 by omega]
      · by_cases ht₀ : t=0
        · subst t; simp [Nat.zero_ne_of_pos (by omega : 0 < k)]
        · simp [he,ht₀])
    (by
      intro q _ t ht
      rw [hreg q ht,cutoffAtomFactor,add_sub_add_left_eq_sub,map_sub,PowerSeries.coeff_monomial]
      by_cases he : t=k
      · subst t
        simp [v]
      · rw [if_neg he,sub_zero]
        by_cases h : k < t
        · simp [v,h]
        · simp [v,h,hlow q t (by omega)])
    n hn
  apply hmark.trans_eq
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro q _
  rw [mul_comm,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro t ht
  rw [hreg q (by omega : n-t ≤ N),mul_comm]
  change _ = v q (n-t)*((markedAbsoluteProduct (S.erase q) k N f).eval 1).coeff t
  congr 2
  simp [markedAbsoluteProduct,p,eval_prod]

#print axioms original_marked_residual_mass
end OpenMathResearch.LongCycleExcedances

import IntermediateAspect18Contour
import Aspect18MinorArithmetic
import RepositoryIntermediateWideMinorSums

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open OpenMathResearch.LongCycleExcedances OpenMathResearch.IntermediateMinorPoles
open Real Finset

private theorem two_exp_le_seventh : exp (-2) ≤ 1/7 := by
  have h : (7:ℝ) ≤ exp 2 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num) 6)
    norm_num [sum_range_succ, Nat.factorial]
  rw [exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h

private theorem geometric_minor_range (m : ℕ) :
    (∑ i ∈ range m, (1/7:ℝ)^(i+1)) + (1/6)*(1/7:ℝ)^m = 1/6 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    rw [pow_succ (1/7:ℝ) (m+1), pow_succ (1/7:ℝ) m]
    linear_combination ih

private theorem weighted_minor_range (m : ℕ) :
    (∑ i ∈ range m, (2*(i+1:ℕ)+1:ℝ)*(1/7:ℝ)^(i+1)) +
      ((m:ℝ)/3+5/9)*(1/7:ℝ)^m = 5/9 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    rw [pow_succ (1/7:ℝ) (m+1), pow_succ (1/7:ℝ) m]
    push_cast
    linear_combination ih

private theorem wide_geometric_minor_sums (I : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ I, f i ≤ exp (-2*((i+1:ℕ):ℝ))) :
    (∑ i ∈ I, f i) ≤ 1/6 ∧ (∑ i ∈ I, (2*(i+1:ℕ)+1:ℝ)*f i) ≤ 5/9 := by
  let q : ℝ := 1/7
  let m := I.sup id+1
  have hsub : I ⊆ range m := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  have hq (i : ℕ) (hi : i ∈ I) : f i ≤ q^(i+1) := by
    have h := hf i hi
    rw [mul_comm (-2:ℝ), exp_nat_mul] at h
    exact h.trans (pow_le_pow_left₀ (exp_pos _).le two_exp_le_seventh _)
  constructor
  · refine (sum_le_sum hq).trans ((sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_)
    · intro i _ _
      dsimp [q]
      positivity
    · have h := geometric_minor_range m
      linarith only [h, show (0:ℝ) ≤ (1/6)*(1/7:ℝ)^m by positivity]
  · refine (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hq i hi) (by positivity))).trans
      ((sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_)
    · intro i _ _
      dsimp [q]
      positivity
    · have h := weighted_minor_range m
      linarith only [h, show (0:ℝ) ≤ ((m:ℝ)/3+5/9)*(1/7:ℝ)^m by positivity]

/-- The enclosed original minor poles fit the two relaxed signed budgets. -/
theorem original_intermediate_aspect18_minor_caps {n k : ℕ}
    (hn : 1000 ≤ n) (hN : n < 10000) (hk : 50 ≤ k) (hK : k ≤ 454) (ha : 18*k ≤ n)
    {s R : ℝ} (hs : 0 ≤ s) (hcap : R ≤ (1+3/(k:ℝ))*‖fourierRowPole s 0‖)
    (hm : 1 ≤ (n:ℝ)*(π/‖fourierRowPole s 0‖)^2) : OriginalMinorPoleCaps n k s R (1/6) (5/9) := by
  intro I p r w T u henc
  have hr2 : r^2=s^2+π^2 := by
    change ‖numeratorPole s 0‖^2 = s^2+π^2
    simpa only [Int.cast_zero,mul_zero,zero_add,one_mul] using literal_pole_norm_sq s 0
  have hr : 0 < r := by nlinarith [sq_nonneg s,norm_nonneg p,sq_pos_of_pos pi_pos]
  let f (i : ℕ) := (r/‖w i‖)^n * ‖T (w i)/T p‖
  have hf (i : ℕ) (hi : i ∈ I) : f i ≤ exp (-2*((i+1:ℕ):ℝ)) := by
    exact original_intermediate_minor_ratio_from_boxes (decay := 2) hn hN (by omega) ha
      (aspect18_checked_box hk hK) hs ((henc i hi).trans hcap) hm
  obtain ⟨hplain,hweighted⟩ := wide_geometric_minor_sums I f hf
  have hc (i : ℕ) (_hi : i ∈ I) : ‖(r:ℂ)/w i-((s/r:ℝ):ℂ)‖ ≤ (2*(i+1:ℕ)+1:ℝ)*(π/r) := by
    let m : ℝ := 2*(i+1:ℕ)+1
    have hw : w i=(s:ℂ)+((m*π:ℝ):ℂ)*Complex.I := by
      change coherentPole s ((i+1:ℕ):ℤ) = _
      dsimp only [m,coherentPole]; push_cast; ring
    have hm' : 1 ≤ m := by
      dsimp [m]
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    rw [hw]
    exact neighbor_pole_displacement pi_pos hr hm' hr2
  exact normalized_minor_residue_sums hr.le (div_pos pi_pos hr).le (s/r:ℝ) w
    (fun i => T (w i)) (T p) I (fun i _ => principal_radius_le_minor s i)
    (fun i _ => hr.trans_le (principal_radius_le_minor s i)) hc hplain hweighted

#print axioms wide_geometric_minor_sums
#print axioms original_intermediate_aspect18_minor_caps
end RepositoryQuotientAudit

import OccupationSignedPrincipalLoss
import LiteralPrincipalTilt
import WeightedMarkedBins

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Polynomial Real CycleProbability
open scoped PowerSeries

/-- The nonnegative allowance for one companion, in terms of its
signed sine in the first block and its modulus at later degrees. -/
def principalSingletonAllowance (k t : ℕ) (θ : ℝ) (q : ℤ) (cap : ℝ) : ℝ :=
  if k ≤ t ∧ t < 2*k then
    |originalNumeratorCoeff k t| * ‖(pairedPoleDenom (cos θ) (sin θ) q)⁻¹‖^(t-1) * cap /
      (2 * |(q:ℝ)| * sin θ)
  else ‖PowerSeries.coeff (R := ℂ) t (occupiedPrimitive k (cos θ) (sin θ) 0 q)‖

private theorem principal_singleton_allowance_nonneg {k t : ℕ} {θ : ℝ} (hS : 0 < sin θ)
    (q : ℤ) {cap : ℝ} (hcap : 0 ≤ cap) : 0 ≤ principalSingletonAllowance k t θ q cap := by
  unfold principalSingletonAllowance
  split <;> positivity

private theorem principal_singleton_allowance_le {k t : ℕ} (hk : 2 ≤ k) (ht : 0<t)
    {θ : ℝ} (hS : 0 < sin θ) {q : ℤ} (hq : q ≠ 0) (cap : ℝ)
    (hcap : ∀ j, t=j+1 → k ≤ t → t < 2*k → centeredPrincipalSignedSine k j θ q ≤ cap) :
    -(PowerSeries.coeff (R := ℂ) t (occupiedPrimitive k (cos θ) (sin θ) 0 q)*
      pairedPoleDenom (cos θ) (sin θ) 0^t).re ≤ principalSingletonAllowance k t θ q cap := by
  unfold principalSingletonAllowance
  by_cases H : k≤t ∧ t<2*k
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [if_pos H,show j+1-1=j by omega]
    exact centered_principal_primitive_loss_le hk H.1 H.2 hS hq (hcap j rfl H.1 H.2)
  · rw [if_neg H]
    apply le_trans (neg_le_abs _)
    apply (Complex.abs_re_le_norm _).trans_eq
    rw [norm_mul,norm_pow,principal_angular_unit,one_pow,mul_one]

private theorem eval_signed_mark (k N : ℕ) (c : ℕ → ℝ) (t : ℕ) :
    ((markDegreeBin k N c).eval 1).coeff t = if t ∈ Icc k N then c t else 0 := by
  simp only [markDegreeBin,eval_finsetSum,eval_monomial,one_pow,mul_one,finsetSum_coeff]
  by_cases ht : t ∈ Icc k N
  · rw [if_pos ht,sum_eq_single_of_mem t ht]
    · simp
    · intro s _ hs
      simp [coeff_monomial,hs]
  · rw [if_neg ht]
    apply sum_eq_zero
    intro s hs
    have hne : s ≠ t := by rintro rfl; exact ht hs
    simp [coeff_monomial,hne]

/-- The actual centered coefficient is bounded by a signed marked
singleton part and the unsigned multiple-occupation part. -/
theorem occupied_principal_signed_marked_comparison {k N t : ℕ} (hk : 2 ≤ k)
    (ht : 0<t) (htN : t ≤ N) {θ : ℝ} (hS : 0 < sin θ) (A : Finset ℤ) (cap : ℕ → ℤ → ℝ)
    (hcap : ∀ j, t=j+1 → k ≤ t → t < 2*k → ∀ q ∈ A.erase 0,
      centeredPrincipalSignedSine k j θ q ≤ cap t q) :
    let T := A.erase 0
    let F := occupiedPrimitive k (cos θ) (sin θ) 0
    let L := ∑ q ∈ T, markDegreeBin k N (fun s => principalSingletonAllowance k s θ q (cap s q))
    let M := markedMultiple T (fun q => markDegreeBin k N
      (fun s => ‖PowerSeries.coeff (R := ℂ) s (F q)‖));
    -((occupiedCoeffAt k t θ A 0)*pairedPoleDenom (cos θ) (sin θ) 0^t).re ≤
      (L.eval 1).coeff t + (M.eval 1).coeff t := by
  let T := A.erase 0
  let F := occupiedPrimitive k (cos θ) (sin θ) 0
  let w := pairedPoleDenom (cos θ) (sin θ) 0
  let c := PowerSeries.coeff (R := ℂ) t
  let P := ∏ q ∈ T, (1+F q)
  let R := P-1-∑ q ∈ T, F q
  let L := ∑ q ∈ T, markDegreeBin k N (fun s => principalSingletonAllowance k s θ q (cap s q))
  let M := markedMultiple T (fun q => markDegreeBin k N
    (fun s => ‖PowerSeries.coeff (R := ℂ) s (F q)‖))
  have hs : c P = c R+∑ q ∈ T, c (F q) := by
    simp only [R,c,map_sub,map_sum,PowerSeries.coeff_one,if_neg ht.ne',sub_zero,sub_add_cancel]
  have hM : -(c R*w^t).re ≤ (M.eval 1).coeff t := by
    have hdom := marked_multiple_dominates T k N F
      (fun q _ s h => occupied_primitive_below (originalProbability_spec hk) (by omega) h _ _ 0 q) htN
    calc
      _ ≤ ‖c R*w^t‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ = ‖c R‖ := by rw [norm_mul,norm_pow,principal_angular_unit,one_pow,mul_one]
      _ ≤ _ := hdom
  have hL : ∀ q ∈ T, -(c (F q)*w^t).re ≤
      ((markDegreeBin k N (fun s => principalSingletonAllowance k s θ q (cap s q))).eval 1).coeff t := by
    intro q hq
    rw [eval_signed_mark]
    by_cases hc : k ≤ t
    · rw [if_pos (mem_Icc.mpr ⟨hc,htN⟩)]
      exact principal_singleton_allowance_le hk ht hS (ne_of_mem_erase hq) (cap t q)
        (fun j htj hk' htwice => hcap j htj hk' htwice q hq)
    · rw [if_neg (fun h => hc (mem_Icc.mp h).1)]
      rw [show c (F q)=0 from occupied_primitive_below (originalProbability_spec hk) (by omega)
        (lt_of_not_ge hc) _ _ 0 q]
      simp
  change -(c P*w^t).re ≤ (L.eval 1).coeff t + (M.eval 1).coeff t
  rw [hs, add_mul, sum_mul, Complex.add_re]
  have hre : ((∑ q ∈ T, c (F q)*w^t)).re=∑ q ∈ T,(c (F q)*w^t).re :=
    map_sum Complex.reAddGroupHom (fun q => c (F q)*w^t) T
  rw [hre,neg_add_rev,←sum_neg_distrib]
  have hsum := sum_le_sum hL
  simp only [L,eval_finsetSum,finsetSum_coeff]
  exact add_le_add hsum hM

/-- The signed allowances can be summed once per bin, using exactly the
same joint degree/bin constraints as the multiple-occupation budget. -/
theorem signed_principal_row_marked_deficit {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    {θ : ℝ} (hS : 0 < sin θ) (A : Finset ℤ) (cap : ℕ → ℤ → ℝ) (budget : ℕ → ℝ)
    (hcap0 : ∀ t q, 0 ≤ cap t q)
    (hcap : ∀ j, k≤j+1 → j+1<2*k → ∀ q ∈ A.erase 0,
      centeredPrincipalSignedSine k j θ q ≤ cap (j+1) q)
    (hb : ∀ b, 0 ≤ budget b)
    (hweight : ∀ b t, t ≤ n → 4*t ≤ k*b → k*b ≤ 5*t →
      (if 0<t then (k:ℝ)*cutoffWeight k (originalProbability k) (n-t) else 0) ≤ budget b) :
    let d := originalProbability k
    let T := A.erase 0
    let F := occupiedPrimitive k (cos θ) (sin θ) 0
    let L := ∑ q ∈ T, markDegreeBin k n (fun s => principalSingletonAllowance k s θ q (cap s q))
    let M := markedMultiple T (fun q => markDegreeBin k n
      (fun s => ‖PowerSeries.coeff (R := ℂ) s (F q)‖))
    (k:ℝ)*d n-(k:ℝ)*(principalCenteredRow k n d θ A).re ≤
      (∑ b ∈ range (L.natDegree+1), budget b*(forgetDegree L).coeff b) +
      (∑ b ∈ range (M.natDegree+1), budget b*(forgetDegree M).coeff b) := by
  let d := originalProbability k
  let T := A.erase 0
  let F := occupiedPrimitive k (cos θ) (sin θ) 0
  let L := ∑ q ∈ T, markDegreeBin k n (fun s => principalSingletonAllowance k s θ q (cap s q))
  let M := markedMultiple T (fun q => markDegreeBin k n
    (fun s => ‖PowerSeries.coeff (R := ℂ) s (F q)‖))
  let weight (t : ℕ) := if 0<t then (k:ℝ)*cutoffWeight k d (n-t) else 0
  have hs := signed_principal_row_deficit hk hn θ A (fun t => (L.eval 1).coeff t+(M.eval 1).coeff t)
    (fun t ht ht' => occupied_principal_signed_marked_comparison hk ht' (by
      have := mem_range.mp ht
      omega) hS A cap (fun j he h₁ h₂ q hq => by
        subst t
        exact hcap j h₁ h₂ q hq))
  have hL0 (b t : ℕ) : 0 ≤ (L.coeff b).coeff t := by
    simp only [L,finsetSum_coeff,coeff_markDegreeBin]
    apply sum_nonneg
    intro q _
    split
    · exact principal_singleton_allowance_nonneg hS q (hcap0 t q)
    · exact le_rfl
  have hLsup (b t : ℕ) (ht : (L.coeff b).coeff t ≠ 0) : 4*t ≤ k*b ∧ k*b ≤ 5*t := by
    by_contra h
    apply ht
    simp only [L,finsetSum_coeff,coeff_markDegreeBin]
    apply sum_eq_zero
    intro q _
    apply if_neg
    intro hp
    apply h
    rw [← hp.2]
    exact degreeBin_bounds (by omega) (mem_Icc.mp hp.1).1
  have hM0 (b t : ℕ) : 0 ≤ (M.coeff b).coeff t :=
    marked_multiple_nonnegative T k n _ (fun _ _ _ => norm_nonneg _) b t
  have hMsup (b t : ℕ) (ht : (M.coeff b).coeff t ≠ 0) : 4*t ≤ k*b ∧ k*b ≤ 5*t := by
    by_contra h
    exact ht (literal_multiple_support A (by omega : 0<k) n (cos θ) (sin θ) 0 h)
  have hLbound := weighted_marked_cost L n weight budget hL0 hb (fun b t ht hm =>
    hweight b t ht (hLsup b t hm).1 (hLsup b t hm).2)
  have hMbound := weighted_marked_cost M n weight budget hM0 hb (fun b t ht hm =>
    hweight b t ht (hMsup b t hm).1 (hMsup b t hm).2)
  refine hs.trans ?_
  have hsum (t : ℕ) :
      (if 0<t then (k:ℝ)*cutoffWeight k d (n-t)*((L.eval 1).coeff t+(M.eval 1).coeff t) else 0) =
        weight t*(L.eval 1).coeff t+weight t*(M.eval 1).coeff t := by
    unfold weight
    split <;> simp [mul_add]
  change (∑ t ∈ range (n+1),
    if 0<t then (k:ℝ)*cutoffWeight k d (n-t)*((L.eval 1).coeff t+(M.eval 1).coeff t) else 0) ≤ _
  have hsplit : (∑ t ∈ range (n+1),
      if 0<t then (k:ℝ)*cutoffWeight k d (n-t)*((L.eval 1).coeff t+(M.eval 1).coeff t) else 0) =
      ∑ t ∈ range (n+1), (weight t*(L.eval 1).coeff t+weight t*(M.eval 1).coeff t) :=
    sum_congr rfl (fun t _ => hsum t)
  rw [hsplit,sum_add_distrib]
  exact add_le_add hLbound hMbound

/-- The signed singleton discount and the subtraction of the linear
envelope in the multiple part use the same coefficients. -/
theorem weighted_signed_bin_budget (L M : ℝ[X][X]) {N : ℕ}
    (weight full linear saving : ℕ → ℝ) (hw : ∀ b ≤ N, 0 ≤ weight b)
    (hzero : ∀ b, N < b → weight b=0)
    (hL : ∀ b ≤ N, (forgetDegree L).coeff b ≤ linear b-saving b)
    (hM : ∀ b ≤ N, (forgetDegree M).coeff b ≤ full b-linear b) :
    (∑ b ∈ range (L.natDegree+1), weight b*(forgetDegree L).coeff b)+
      (∑ b ∈ range (M.natDegree+1), weight b*(forgetDegree M).coeff b) ≤
      ∑ b ∈ range (N+1), weight b*(full b-saving b) := by
  have truncate (P : ℝ[X][X]) :
      (∑ b ∈ range (P.natDegree+1), weight b*(forgetDegree P).coeff b) =
        ∑ b ∈ range (N+1), weight b*(forgetDegree P).coeff b := by
    by_cases h : P.natDegree ≤ N
    · apply sum_subset (range_mono (by omega))
      intro b _ hb
      have hgt : P.natDegree < b := by
        have hn : ¬ b < P.natDegree+1 := fun ht => hb (mem_range.mpr ht)
        omega
      rw [forgetDegree,coeff_map,coeff_eq_zero_of_natDegree_lt hgt,map_zero,mul_zero]
    · symm
      apply sum_subset (range_mono (by omega))
      intro b _ hb
      have hgt : N < b := by
        have hn : ¬ b < N+1 := fun ht => hb (mem_range.mpr ht)
        omega
      rw [hzero b hgt,zero_mul]
  rw [truncate L,truncate M,←sum_add_distrib]
  apply sum_le_sum
  intro b hb
  have hb' : b ≤ N := by have := mem_range.mp hb; omega
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw b hb')
  linarith only [hL b hb',hM b hb']

#print axioms occupied_principal_signed_marked_comparison
#print axioms signed_principal_row_marked_deficit
#print axioms weighted_signed_bin_budget
end OpenMathResearch.LongCycleExcedances

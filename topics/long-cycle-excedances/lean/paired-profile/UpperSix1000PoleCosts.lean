import UpperSix1000Envelope
import RepositoryMultipleAtom
import RepositoryCutoffJump
import CoarseBinHeads
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Finset Real Polynomial CycleProbability
open scoped PowerSeries
open private finite_marked_degree from AtomWindowAggregate

private theorem upper_six_1000_multiple_scaled {k n b : ℕ} {d : ℕ→ℝ} (hd : Spec k d)
    (hk : 1000 ≤ k) (hn : 0 < n) (hnX : n ≤ 6*k) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) (A : Finset ℤ) (a : ℤ) (t : ℕ)
    (hb : 0 < b) (h240 : b ≤ 240) :
    literalMultipleAt k n b t θ A a ≤ ((upperSix1000Radius:ℝ)/((k:ℝ)*sin θ))^2*
      (((upperSix1000Ledger b:ℝ)-(upperSix1000Linear b:ℝ))/linearScale) := by
  let T := A.erase a
  let p := fun v => forgetDegree (literalMarkedPrimitive k (n+1) (cos θ) (sin θ) a v)
  have hK : 0 < k := by omega
  have hKS : 0 < (k:ℝ)*sin θ := by positivity
  have hA : (0:ℝ) ≤ upperSix1000Radius := by norm_num [upperSix1000Radius]
  have hu := (div_le_one hKS).mpr (upper_six_1000_radius_le hk hnX hS hU)
  have hmarked := (marked_bin_bounds T k (n+1)
    (fun v s => ‖PowerSeries.coeff (R := ℂ) s (occupiedPrimitive k (cos θ) (sin θ) a v)‖)
    (fun _ _ _ => norm_nonneg _) b t).2
  apply hmarked.trans
  apply scaled_multiple_budget_square T p _ _ (by decide : 0 < linearScale) upperSix1000Linear (upperSix1000Ledger)
    upper_six_1000_linear_zero (upper_six_1000_ledger_zero) (div_nonneg hA hKS.le) hu _ upper_six_1000_recurrence hb h240
  · intro v _ i
    dsimp [p,literalMarkedPrimitive]
    rw [coeff_forgetDegree_markDegreeBin]
    exact sum_nonneg (fun _ _ => by split <;> positivity)
  · intro v _
    dsimp [p,literalMarkedPrimitive]
    rw [coeff_forgetDegree_markDegreeBin]
    apply sum_eq_zero
    intro s hs
    have hh := (degreeBin_bounds hK (mem_Icc.mp hs).1).1
    apply if_neg
    intro he
    rw [he,Nat.mul_zero] at hh
    have := (mem_Icc.mp hs).1
    omega
  · exact fun i _ => upper_six_1000_scaled_linear_of_spec (N:=n+1) hd hk hn hnX hS hU A a

private theorem upper_six_1000_multiple_bin {k n lower upper b t : ℕ} {d : ℕ→ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hupper : upper ≤ 6) (hnX : n ≤ upper*k)
    (hl : 0 < lower) (hlo : lower*k ≤ n) (he : t+k=n+1)
    {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2) {uCap : ℝ}
    (huCap : (upperSix1000Radius:ℝ)/((k:ℝ)*sin θ) ≤ uCap)
    (A : Finset ℤ) (a : ℤ) :
    atomMultipleWeight k b n t θ A a ≤ uCap *
      atomMultiplePoleBudgetOnRange lower upper upper b upperSix1000Radius
        (upperSix1000Ledger) upperSix1000Linear a := by
  let A₀ : ℝ := upperSix1000Radius
  let gap := ((upperSix1000Ledger b:ℝ)-(upperSix1000Linear b:ℝ))/linearScale
  let u := A₀/((k:ℝ)*sin θ)
  have hn6 := hnX.trans (Nat.mul_le_mul_right k hupper)
  have hn : 0 < n := (Nat.mul_pos hl (by omega : 0 < k)).trans_le hlo
  have hA : 0 < A₀ := by norm_num [A₀,upperSix1000Radius]
  have hKS : 0 < (k:ℝ)*sin θ := by positivity
  have hu : 0 < u := div_pos hA hKS
  have hcap : 0 ≤ uCap := hu.le.trans huCap
  by_cases hm : 4*(lower-1) < b ∧ b+5 ≤ 5*upper
  · rw [atomMultiplePoleBudgetOnRange,if_pos hm]
    have hbin := upper_six_1000_multiple_scaled hd hk hn hn6 hS hU A a t
      (show 0 < b by omega) (by omega)
    have hgap : 0 ≤ gap := nonneg_of_mul_nonneg_right
      ((literal_multiple_at_nonnegative k n b t θ A a).trans hbin) (sq_pos_of_pos hu)
    let ρ := valueKernel lower upper b a
    have hρ : 0 ≤ ρ := inv_nonneg.mpr (Even.pow_nonneg (by decide : Even 96) _)
    by_cases hsupp : 4*t ≤ k*b ∧ k*b ≤ 5*t
    · have hker := atom_kernel_on_bin (by omega) hl hlo hnX he hsupp.1 hS hU a
      have hscale := atom_angle_scale (by omega : 0 < k) hnX hS hA.le
        (by norm_num : (0:ℝ) < 6/5) hU
      unfold atomMultipleWeight
      calc
        _ ≤ (u^2*gap)*ρ/sin θ := div_le_div_of_nonneg_right
          (mul_le_mul hbin hker (by positivity) (mul_nonneg (sq_nonneg u) hgap)) hS.le
        _ = u*((u/sin θ)*gap*ρ) := by ring
        _ ≤ u*(A₀*upper/(6/5)*gap*ρ) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hgap) hρ) hu.le
        _ ≤ _ := mul_le_mul_of_nonneg_right huCap
          (mul_nonneg (mul_nonneg (by positivity) hgap) hρ)
    · have hzero := literal_multiple_support A (by omega : 0 < k) (n+1) (cos θ) (sin θ) a hsupp
      change literalMultipleAt k n b t θ A a=0 at hzero
      rw [atomMultipleWeight,hzero,zero_mul,zero_div]
      exact mul_nonneg hcap (mul_nonneg (mul_nonneg (by positivity) hgap) hρ)
  · have hsupp : ¬(4*t ≤ k*b ∧ k*b ≤ 5*t) :=
      fun h => hm (atom_bin_interval (by omega : 5 < k) hl hlo hnX he h.1 h.2)
    have hzero := literal_multiple_support A (by omega : 0 < k) (n+1) (cos θ) (sin θ) a hsupp
    change literalMultipleAt k n b t θ A a=0 at hzero
    rw [atomMultipleWeight,hzero,zero_mul,zero_div,atomMultiplePoleBudgetOnRange,if_neg hm,mul_zero]

private theorem upper_six_1000_multiple_one_pole {k n lower upper t : ℕ} {d : ℕ→ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hupper : upper ≤ 6) (hnX : n ≤ upper*k)
    (hl : 0 < lower) (hlo : lower*k ≤ n) (he : t+k=n+1)
    {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2) {uCap : ℝ}
    (huCap : (upperSix1000Radius:ℝ)/((k:ℝ)*sin θ) ≤ uCap)
    (A : Finset ℤ) (a : ℤ) :
    ‖occupiedMultipleResidual k t θ A a‖*‖(pairedPoleDenom (cos θ) (sin θ) a)⁻¹‖^k/sin θ ≤
      uCap * ∑ b ∈ range 241,
        atomMultiplePoleBudgetOnRange lower upper upper b upperSix1000Radius
          (upperSix1000Ledger) upperSix1000Linear a := by
  let P := markedMultiple (A.erase a) (literalMarkedPrimitive k (n+1) (cos θ) (sin θ) a)
  let ρ := ‖(pairedPoleDenom (cos θ) (sin θ) a)⁻¹‖
  have hp : ‖occupiedMultipleResidual k t θ A a‖ ≤ (P.eval 1).coeff t :=
    marked_multiple_dominates _ _ _ _ (fun v _ s hs => occupied_primitive_below hd (by omega) hs _ _ a v)
      (show t ≤ n+1 by omega)
  have hcut (b : ℕ) (hb : 240 < b) : (P.coeff b).coeff t=0 := by
    apply literal_multiple_support _ (by omega : 0 < k)
    intro h
    have hh := (atom_bin_interval (by omega : 5 < k) hl hlo hnX he h.1 h.2).2
    omega
  rw [finite_marked_degree P 240 t hcut] at hp
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (pow_nonneg (norm_nonneg _) k)) hS.le).trans
  rw [sum_mul,sum_div,mul_sum]
  exact sum_le_sum (fun b _ => upper_six_1000_multiple_bin hd hk hupper hnX hl hlo he hS hU huCap A a)

def upperSix1000MultipleHead (lower upper : ℕ) : ℝ :=
  let A₀ : ℝ := upperSix1000Radius
  ∑ b ∈ range 241, if 4*(lower-1) < b ∧ b+5 ≤ 5*upper then
    A₀*upper/(6/5)*(((upperSix1000Ledger b:ℝ)-(upperSix1000Linear b:ℝ))/linearScale)*
      zerothMomentBound (valueShape lower upper b) 31 else 0

theorem upper_six_1000_multiple_head {k n lower upper t : ℕ} {d : ℕ→ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hupper : upper ≤ 6) (hnX : n ≤ upper*k)
    (hl : 0 < lower) (hlo : lower*k ≤ n) (he : t+k=n+1)
    {θ : ℝ} (hS : 0 < sin θ) (hU : 6/5 ≤ (n:ℝ)*sin θ^2) {uCap : ℝ}
    (huCap : (upperSix1000Radius:ℝ)/((k:ℝ)*sin θ) ≤ uCap) (A : Finset ℤ) :
    finiteMultipleAtom k t θ A ≤ uCap * upperSix1000MultipleHead lower upper := by
  have hx : upper ≤ 68 := by omega
  have hu : 0 < upper := by
    by_contra! h
    have hnz : n ≤ 0 := by simpa only [show upper=0 by omega,zero_mul] using hnX
    exact (Nat.not_lt_of_ge (hlo.trans hnz)) (Nat.mul_pos hl (by omega))
  have hA : 0 < (upperSix1000Radius:ℝ) := by norm_num [upperSix1000Radius]
  have hcap : 0 ≤ uCap :=
    (div_nonneg hA.le (mul_nonneg (Nat.cast_nonneg k) hS.le)).trans huCap
  apply (sum_le_sum (s:=A) (fun a _ => upper_six_1000_multiple_one_pole hd hk hupper hnX hl hlo he hS hU huCap A a)).trans
  rw [←mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ hcap
  unfold upperSix1000MultipleHead
  dsimp only
  apply sum_le_sum
  intro b hb
  by_cases h : 4*(lower-1) < b ∧ b+5 ≤ 5*upper
  · simp only [atomMultiplePoleBudgetOnRange,if_pos h]
    rw [←mul_sum]
    let c := valueShape lower upper b
    have hfrac : 1/48 ≤ valueBinFraction lower upper b :=
      (one_div_le_one_div_of_le (by exact_mod_cast hu : (0:ℝ) < upper) (by exact_mod_cast hx : (upper:ℝ) ≤ 48)).trans
        (le_max_left ..)
    have hc : (1/7680:ℝ) ≤ c := by dsimp [c,valueShape]; linarith
    have hg : 1 ≤ 3*c*(2*((31:ℕ):ℝ)+1)^2 := by norm_num; linarith
    have hg₀ := rounded_gap_nonnegative (by decide : 0 < linearScale) upperSix1000Linear (upperSix1000Ledger) (upper_six_1000_ledger_zero) upper_six_1000_recurrence
      (show 0 < b by omega) (show b ≤ 240 by have := mem_range.mp hb; omega)
    have hgap : 0 ≤ (upperSix1000Ledger b:ℝ)-(upperSix1000Linear b:ℝ) := sub_nonneg.mpr (by exact_mod_cast hg₀)
    exact mul_le_mul_of_nonneg_left (all_pole_zeroth_moment (by linarith : 0 < c) 31 hg A)
      (mul_nonneg (div_nonneg (mul_nonneg hA.le (Nat.cast_nonneg upper)) (by norm_num))
        (div_nonneg hgap (Nat.cast_nonneg linearScale)))
  · simp [atomMultiplePoleBudgetOnRange,h]

theorem upper_six_1000_nonprincipal_head {k n lower upper : ℕ} {d : ℕ→ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hupper : upper ≤ 6) (hnX : n ≤ upper*k)
    (hl : 0 < lower) (hlo : lower*k ≤ n) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) (A : Finset ℤ) :
    finiteNonprincipalValueCost k n d θ A ≤ nonprincipalHeadEstimate lower upper (upperSix1000Ledger) := by
  have h48 : upper ≤ 68 := by omega
  have hn : 0 < n := (Nat.mul_pos hl (by omega : 0 < k)).trans_le hlo
  have hn6 := hnX.trans (Nat.mul_le_mul_right k hupper)
  have hpos : 0 < upper := by
    by_contra! h
    have hnz : n ≤ 0 := by simpa only [show upper = 0 by omega,zero_mul] using hnX
    exact (Nat.not_lt_of_ge (hlo.trans hnz)) (Nat.mul_pos hl (by omega))
  let T := (A.erase 0).erase (-1)
  have h0 : 0 ∉ T := by simp [T]
  have hm : (-1:ℤ) ∉ T := by simp [T]
  have hpoint (a:ℤ) := nonprincipal_value_one_pole hd (by omega) hl h48 hnX hlo hS hU A a
    (by decide : 0 < linearScale) upperSix1000Linear (upperSix1000Ledger) upper_six_1000_linear_zero
    (upper_six_1000_ledger_zero) (fun i _ => upper_six_1000_linear_of_spec (N:=n+1) hd hk hn hn6 hS hU A a)
    upper_six_1000_recurrence
  apply (sum_le_sum (s:=T) (fun a _ => hpoint a)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (nonprincipal_bin_lattice lower b hpos h48 T h0 hm)
    (div_nonneg (Nat.cast_nonneg (upperSix1000Ledger b)) (Nat.cast_nonneg linearScale))

private theorem upper_six_1000_regular_one_pole {k n lower upper : ℕ} {d : ℕ→ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hupper : upper ≤ 6) (hnX : n ≤ upper*k)
    (hl : 0 < lower) (hlo : lower*k ≤ n) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) (A : Finset ℤ) (a : ℤ) :
    (∑ t ∈ range (n+2), scaledRegularTerm k n t d θ a*
      ‖PowerSeries.coeff (R := ℂ) t (∏ v ∈ A.erase a, (1+occupiedPrimitive k (cos θ) (sin θ) a v))‖) ≤
        ∑ b ∈ range 241, regularPoleBudget lower upper b upperSix1000Radius a*
          ((upperSix1000Ledger b:ℝ)/linearScale) := by
  have hn : 0 < n := (Nat.mul_pos hl (by omega : 0 < k)).trans_le hlo
  have hn6 := hnX.trans (Nat.mul_le_mul_right k hupper)
  have hA : 0 < (upperSix1000Radius:ℝ) := by norm_num [upperSix1000Radius]
  have hAS := upper_six_1000_radius_le hk hn6 hS hU
  apply finite_weighted_bin_cost A a (by omega : 0 < k) (cos θ) (sin θ) _ _ _ _ _ _ _
    (by decide : 0 < linearScale) upperSix1000Linear (upperSix1000Ledger) upper_six_1000_linear_zero
    (upper_six_1000_ledger_zero) (fun i _ => upper_six_1000_linear_of_spec (N:=n+1) hd hk hn hn6 hS hU A a)
    upper_six_1000_recurrence
  · intro v _ t ht
    exact occupied_primitive_below hd (by omega) ht _ _ a v
  · intro t
    unfold scaledRegularTerm
    split <;> positivity
  · exact fun b => regularPoleBudget_nonneg _ _ _ hA _
  · intro b hb
    simp only [regularPoleBudget,if_neg (show ¬b+5 ≤ 5*upper by omega)]
  · intro b t _ ht₁ ht₂
    exact regular_term_on_bin hd (by omega) hl hnX hlo ht₁ ht₂ hS hU hA hAS a

def upperSix1000RegularCost (lower upper : ℕ) : ℚ :=
  ∑ b ∈ range 241, coarseRegularBinCost lower upper b upperSix1000Radius*
    ((upperSix1000Ledger b:ℚ)/linearScale)

theorem upper_six_1000_regular_head {k n lower upper : ℕ} {d : ℕ→ℝ}
    (hd : Spec k d) (hk : 1000 ≤ k) (hupper : upper ≤ 6) (hnX : n ≤ upper*k)
    (hl : 0 < lower) (hlo : lower*k ≤ n) {θ : ℝ} (hS : 0 < sin θ)
    (hU : 6/5 ≤ (n:ℝ)*sin θ^2) (A : Finset ℤ) :
    finiteRegularCost k n d θ A ≤ (upperSix1000RegularCost lower upper:ℝ) := by
  have hx : upper ≤ 68 := by omega
  have hu : 0 < upper := by
    by_contra! h
    have hnz : n ≤ 0 := by simpa only [show upper=0 by omega,zero_mul] using hnX
    exact (Nat.not_lt_of_ge (hlo.trans hnz)) (Nat.mul_pos hl (by omega))
  have hR : 0 < upperSix1000Radius := by norm_num [upperSix1000Radius]
  have hA : 0 < (upperSix1000Radius:ℝ) := by exact_mod_cast hR
  apply (sum_le_sum (s:=A) (fun a _ =>
    upper_six_1000_regular_one_pole hd hk hupper hnX hl hlo hS hU A a)).trans
  unfold upperSix1000RegularCost
  rw [sum_comm,Rat.cast_sum]
  apply sum_le_sum
  intro b _
  rw [←sum_mul]
  push_cast
  exact mul_le_mul_of_nonneg_right
    ((regular_bin_lattice lower b hu hx hA A).trans
      (regular_bin_cost_le_coarse lower b hu hx hR))
    (div_nonneg (Nat.cast_nonneg (upperSix1000Ledger b)) (Nat.cast_nonneg linearScale))

#print axioms upper_six_1000_multiple_head
#print axioms upper_six_1000_nonprincipal_head
#print axioms upper_six_1000_regular_head
end OpenMathResearch.LongCycleExcedances

import SuppressionRepresentation
import SuppressionMonotonicity
import AnchoredSingletonBound
import RepositoryColorCombinatorial
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.FiniteSuppression
open Finset LongCycles LongCycleExcedances LongCycleExcedances.ColorAnchor RepositoryQuotientAudit

private def alpha (n k p : ℕ) : ℝ := (enumerator n k).coeff p/(p:ℝ)^n

private theorem acceptance_le_upperQ {n p k b : ℕ} (hp : 0 < p) (hk : 2 ≤ k)
    (hkn : k ≤ n) (hbp : b ≤ p) : acceptance n p k ≤ (upperQ n p k b:ℝ) := by
  by_cases hb : b=0
  · subst b
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have exactRange : (range (a+1)).filter (fun i => i<k-1) = range (k-1) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    have h := anchored_singleton_acceptance_upper (a:=a) hp hk
    rw [exactRange] at h
    change realCount (a+1) p k/(p:ℝ)^(a+1) ≤
      ((1 - missQ a p 1 (k-1)/(p:ℚ) : ℚ):ℝ)
    rw [Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast,
      missQ_eq_color_load hp (by omega : 1≤p) (by omega : k-1≤a+1),Nat.cast_one]
    exact h
  exact acceptance_le_upperQ_rough hp hkn (Nat.pos_of_ne_zero hb) hbp

private theorem alpha_floor_from_corner {n n0 k K p b : ℕ} (hp : 0 < p)
    (hpn : p ≤ n0) (hn : n0 ≤ n) (hk : 2 ≤ k) (hK : k ≤ K) (hKn : K ≤ n0) :
    (((lowerQ n0 p K b-errorQ n0 p : ℚ)):ℝ) ≤ alpha n k p := by
  have e := (original_color_acceptance_error (n:=n) (by omega) hp hk).2
  rw [sub_div] at e
  change acceptance n p k-alpha n k p ≤ _ at e
  rw [←mul_assoc] at e
  have lower := lowerQ_le_acceptance (b:=b) hp hKn
  change (lowerQ n0 p K b:ℝ) ≤ acceptance n0 p K at lower
  have compare := (acceptance_antitone_cutoff (n:=n0) (p:=p) hK).trans
    (acceptance_mono_size (k:=k) hp hn)
  have loss := transform_error_antitone_size hp hpn hn
  simp only [Rat.cast_sub,errorQ,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_natCast,Rat.cast_one]
  unfold transformError at loss
  linarith only [lower,compare,loss,e]

private theorem alpha_ceiling_from_corner {n n1 k K p b : ℕ} (hp : 0 < p)
    (hn : n ≤ n1) (hn0 : 0 < n) (hk : 2 ≤ K) (hK : K ≤ k) (hKn : K ≤ n1)
    (hbp : b ≤ p) : alpha n k p ≤ (upperQ n1 p K b:ℝ) := by
  have e := (original_color_acceptance_error (n:=n) hn0 hp (show 2≤k by omega)).1
  rw [sub_div,sub_nonneg] at e
  change alpha n k p ≤ acceptance n p k at e
  exact e.trans ((acceptance_antitone_cutoff (n:=n) (p:=p) hK).trans
    ((acceptance_mono_size (k:=K) hp hn).trans (acceptance_le_upperQ hp hk hKn hbp)))

/-- A checked rectangle implies strict suppression for both original coefficient ratios. -/
theorem original_box_suppression {b : Box} (hb : b ∈ boxes) {n k h : ℕ}
    (location : b.Covers h n k) :
    let a (p : ℕ) := (enumerator n k).coeff p/(p:ℝ)^n
    max (a h/a (h+1)) (a (h+1)/a h) * Real.exp (-((n:ℝ)/((h:ℝ)+1)^2)) < 1/150 := by
  rcases location with ⟨rfl,hn₀,hn₁,hk₀,hk₁⟩
  obtain ⟨hr,hpn,hKn,hkl,hkN,_,_,hLup,hRup⟩ := box_domains b hb
  have next : 0 < b.rank+1 := by omega
  have leftLo : (b.leftFloor:ℝ) ≤ alpha n k b.rank :=
    alpha_floor_from_corner hr (by omega) hn₀ (by omega) hk₁ hKn
  have rightLo : (b.rightFloor:ℝ) ≤ alpha n k (b.rank+1) :=
    alpha_floor_from_corner next hpn hn₀ (by omega) hk₁ hKn
  have leftUp : alpha n k b.rank ≤ (b.leftCeiling:ℝ) :=
    alpha_ceiling_from_corner hr hn₁ (by omega) hkl hk₀ hkN hLup
  have rightUp : alpha n k (b.rank+1) ≤ (b.rightCeiling:ℝ) :=
    alpha_ceiling_from_corner next hn₁ (by omega) hkl hk₀ hkN hRup
  obtain ⟨lp,rp,lf,rf⟩ := box_budgets b hb
  have lpR : (0:ℝ) < (b.leftFloor:ℝ) := by exact_mod_cast lp
  have rpR : (0:ℝ) < (b.rightFloor:ℝ) := by exact_mod_cast rp
  let x := (n:ℝ)/((b.rank:ℝ)+1)^2
  have expBound : (expLowerQ b.nLo (b.rank+1):ℝ) ≤ Real.exp x := by
    apply (expLowerQ_le_exp _ _).trans
    unfold x
    push_cast
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hn₀) (by positivity))
  have charge {u v U L : ℝ} (up : u ≤ U) (lo : L ≤ v) (hL : 0 < L)
      (cert : 150*U < (expLowerQ b.nLo (b.rank+1):ℝ)*L) :
      u/v < (1/150)*Real.exp x := by
    have hv := hL.trans_le lo
    have rel : 150*u < Real.exp x * v :=
      ((mul_le_mul_of_nonneg_left up (by norm_num)).trans_lt cert).trans_le
        (mul_le_mul expBound lo hL.le (Real.exp_pos _).le)
    apply (div_lt_iff₀ hv).mpr
    linarith only [rel]
  have a := charge leftUp rightLo rpR (by exact_mod_cast lf)
  have b' := charge rightUp leftLo lpR (by exact_mod_cast rf)
  change max (alpha n k b.rank/alpha n k (b.rank+1)) (alpha n k (b.rank+1)/alpha n k b.rank) *
    Real.exp (-x) < 1/150
  rw [Real.exp_neg,←div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr (max_lt a b')

#print axioms original_box_suppression
end OpenMathResearch.FiniteSuppression

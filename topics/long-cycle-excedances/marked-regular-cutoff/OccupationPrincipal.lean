import OccupationRow
import OccupationCosts
import ActualWindowError
import HighAngleCoefficientMass

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability

/-- The full constant term of the principal pair survives. Only occupied
positive degrees enter the budget for this pair, with their actual residual
cutoff probabilities. -/
theorem occupation_principal_loss {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (θ : ℝ) (S : Finset ℤ) :
    let d := originalProbability k
    (k:ℝ)*d n-(k:ℝ)*(principalCenteredRow k n d θ S).re ≤
      ∑ t ∈ range (n+1), (if 0<t then (k:ℝ)*|cutoffWeight k d (n-t)| else 0)*
        ‖occupiedCoeffAt k t θ S 0‖ := by
  let d := originalProbability k
  let w := pairedPoleDenom (cos θ) (sin θ) 0
  let f (t : ℕ) := (cutoffWeight k d (n-t):ℂ)*(occupiedCoeffAt k t θ S 0*w^t)
  have h0 : f 0=(d n:ℂ) := by
    have hz : occupiedCoeffAt k 0 θ S 0=1 :=
      occupied_product_constant (originalProbability_spec hk) (by omega) S (cos θ) (sin θ) 0
    simp [f,hz,cutoffWeight,hn]
  have ht (t : ℕ) : -(k:ℝ)*(f t).re ≤ ((k:ℝ)*|cutoffWeight k d (n-t)|)*‖occupiedCoeffAt k t θ S 0‖ := by
    have hb := (neg_le_abs (f t).re).trans (Complex.abs_re_le_norm _)
    have h := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) k)
    rw [show ‖f t‖= |cutoffWeight k d (n-t)| * ‖occupiedCoeffAt k t θ S 0‖ by
      simp [f,norm_mul,norm_pow,show ‖w‖=1 from principal_angular_unit θ]] at h
    linarith only [h]
  have hsum := sum_le_sum (s:=range n) (fun t _ => ht (t+1))
  rw [←mul_sum] at hsum
  dsimp only
  change _ - (k:ℝ)*(∑ t ∈ range (n+1),f t).re ≤ _
  rw [sum_range_succ',sum_range_succ',h0,Complex.add_re,Complex.ofReal_re]
  have hre : (∑ t ∈ range n, f (t+1)).re=∑ t ∈ range n,(f (t+1)).re :=
    map_sum Complex.reAddGroupHom (fun t => f (t+1)) (range n)
  simp only [hre,lt_self_iff_false,if_false,zero_mul,add_zero,Nat.zero_lt_succ,if_true]
  linarith only [hsum]

theorem occupation_principal_budget {n k K M G : ℕ} (hK : 13 ≤ K) (hKk : K ≤ k) (hn : k ≤ n)
    {x l θ : ℝ} (hl : l*(k:ℝ) ≤ n) (hX : (n:ℝ) ≤ x*k)
    (hM : ⌊5*(x-1+1/(K:ℝ))⌋₊ ≤ M) (S : Finset ℤ)
    (table : OccupationTable k n M G (cos θ) (sin θ) 0 (S.erase 0)) :
    let d := originalProbability k
    (k:ℝ)*d n-(k:ℝ)*(principalCenteredRow k n d θ S).re ≤
      ∑ b ∈ range (M+1), (if b=0 then 0 else max (occupationProb K) (1/occupationLength l b))*
        ((table.coeff b:ℝ)/G) := by
  let d := originalProbability k
  let w (t : ℕ) := if 0<t then (k:ℝ)*|cutoffWeight k d (n-t)| else 0
  let B (b : ℕ) := if b=0 then 0 else max (occupationProb K) (1/occupationLength l b)
  have hk : 2 ≤ k := by omega
  have hB (b : ℕ) : 0 ≤ B b := by
    dsimp only [B]
    split
    · rfl
    · exact (one_div_pos.mpr (occupation_length_pos ..)).le.trans (le_max_right ..)
  apply (occupation_principal_loss hk hn θ S).trans
  apply table.original_cost hk w B (fun t _ => by dsimp only [w]; split <;> positivity) hB
  intro b t ht hbt htb
  by_cases h : 0<t ∧ k ≤ n-t
  · have h₁ : b ≠ 0 := by rintro rfl; simp at hbt; omega
    have hJ : b ≤ M := le_trans (Nat.le_floor (by
      simpa only [Nat.cast_one] using occupation_last_bin (blocks:=1) (by omega : 0 < k) (by omega : 0 < K)
        hKk hX htb (by simp only [one_mul]; omega))) hM
    simp only [w,if_pos h.1,if_pos hJ,B,if_neg h₁]
    apply occupation_old_probability (originalProbability_spec hk) (by omega) h.2 (occupation_length_pos ..)
      _ (occupation_prob_upper hK hKk)
    rw [occupationLength,max_mul_of_nonneg _ _ (Nat.cast_nonneg k),one_mul,max_le_iff]
    exact ⟨by exact_mod_cast h.2,occupation_residual_geometry hl hbt ht⟩
  · have hz : w t=0 := by
      dsimp only [w]
      by_cases he : 0<t
      · simp [he,cutoffWeight,show ¬k ≤ n-t from fun hh => h ⟨he,hh⟩]
      · simp [he]
    rw [hz]
    split
    · exact hB b
    · rfl

#print axioms occupation_principal_loss
#print axioms occupation_principal_budget
end OpenMathResearch.LongCycleExcedances

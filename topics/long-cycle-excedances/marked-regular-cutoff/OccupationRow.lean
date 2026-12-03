import OccupationGeometry
import OccupationValue
import OccupationStar

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability

private theorem occupation_log_nine :
    Real.log (1/(61/100 : ℝ)) ≤ 61/100-1/9 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1/(61/100:ℝ))).mpr
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤61/100-1/9) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The same probability bound is valid throughout the small-cutoff lane. -/
theorem occupation_upper61 {k r : ℕ} (hk : 9 ≤ k) (hr : 2*k ≤ r) :
    (k:ℝ)*originalProbability k r ≤ 61/100 := by
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<9)
    (by exact_mod_cast hk : (9:ℝ)≤k)
  apply upper_of_tangent (originalProbability_spec (by omega)) (by omega)
    (by norm_num : (0:ℝ)<61/100) _ r hr
  linarith only [h,occupation_log_nine]

def occupationProb (K : ℕ) : ℝ := if 100 ≤ K then 4/7 else if 22 ≤ K then 59/100 else 61/100

theorem occupation_prob_upper {K k : ℕ} (hK : 9 ≤ K) (hKk : K ≤ k) :
    ∀ r, 2*k ≤ r → (k:ℝ)*originalProbability k r ≤ occupationProb K := by
  unfold occupationProb
  split
  · exact fun _ hr => original_upper47 (by omega) hr
  split
  · exact fun _ hr => original_upper59 (by omega) hr
  · exact fun _ hr => occupation_upper61 (by omega) hr

def occupationLength (l : ℝ) (b : ℕ) : ℝ := max 1 (l-(b:ℝ)/4)

def occupationRowKernel (e : ℕ) (u x l : ℝ) (a : ℤ) (b : ℕ) : ℝ :=
  occupationKernel e u x (if b=0 then x else occupationLength l b) (primitiveOddNumber a)

theorem occupation_length_pos (l : ℝ) (b : ℕ) : 0 < occupationLength l b :=
  zero_lt_one.trans_le (le_max_left ..)

theorem occupation_regular_weight_pos {g : ℝ} (hg : 0 < g) : 0 < occupationRegWeight g := by
  unfold occupationRegWeight
  split <;> positivity

theorem occupation_row_kernel_nonneg (e : ℕ) {u x l : ℝ} (hu : 0 ≤ u) (hx : 0 < x)
    (a : ℤ) (b : ℕ) : 0 ≤ occupationRowKernel e u x l a b := by
  apply occupation_kernel_nonnegative hu hx
  split
  · exact hx.le
  · exact (occupation_length_pos ..).le

/-- The two ordinary contributions in a supported degree bin of the literal
row, with the full radial exponent retained at bin zero. -/
theorem occupation_row_caps {k K n b t e : ℕ} (hK : 9 ≤ K) (hKk : K ≤ k)
    (he : 0 < e) (hek : 2*e ≤ k) {u x l θ A : ℝ} (hu : 0 ≤ u) (hx : 0 < x)
    (hS : 0 < sin θ) (hload : u ≤ (n:ℝ)*sin θ^2)
    (hl : l*(k:ℝ) ≤ n) (hX : (n:ℝ) ≤ x*k) (hA : 0 < A) (hAs : A ≤ (k:ℝ)*sin θ)
    (hb : 4*t ≤ k*b) (hbt : k*b ≤ 5*t) (a : ℤ) :
    let g := occupationLength l b
    let W := occupationRowKernel e u x l a b
    let M := ⌊5*(x-1+1/(K:ℝ))⌋₊
    let d := originalProbability k
    scaledPoleValueTerm k n t d θ a ≤
      (if b ≤ M then max (occupationProb K) (1/g)*|primitiveOddNumber a| * W else 0) ∧
    scaledRegularTerm k n t d θ a ≤
      (if b ≤ M then occupationRegWeight g*W/A else 0) := by
  let g := occupationLength l b
  let W := occupationRowKernel e u x l a b
  let M := ⌊5*(x-1+1/(K:ℝ))⌋₊
  let d := originalProbability k
  have hk : 2 ≤ k := by omega
  have hd := originalProbability_spec hk
  have hg := occupation_length_pos l b
  have hW := occupation_row_kernel_nonneg e hu hx a b (l:=l)
  have hp : 0 ≤ max (occupationProb K) (1/g) :=
    (one_div_pos.mpr hg).le.trans (le_max_right ..)
  have hv := (occupation_regular_weight_pos hg).le
  by_cases h : k < n+1-t
  · have hr : k ≤ n-t := by omega
    have htn : t ≤ n := by omega
    have hM : b ≤ M := Nat.le_floor (by
      simpa only [Nat.cast_one] using occupation_last_bin (blocks:=1) (by omega : 0 < k) (by omega : 0 < K)
        hKk hX hbt (by simp only [one_mul]; omega))
    have hlen : g*(k:ℝ) ≤ ((n-t:ℕ):ℝ) := by
      dsimp only [g,occupationLength]
      rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg k),one_mul,max_le_iff]
      exact ⟨by exact_mod_cast hr,occupation_residual_geometry hl hb htn⟩
    have hrad : ‖primitiveAngularPole a θ‖^(n+1-t) ≤ W :=
      occupation_row_radial he hek hu hx hS hload hl hX hb h a
    dsimp only
    rw [if_pos hM,if_pos hM]
    exact ⟨occupation_value_cap d hS a
      (occupation_old_probability hd (by omega) hr hg hlen (occupation_prob_upper hK hKk)) hrad,
      occupation_jump_cap (by omega) d hS a hv hW hA hAs
        (fun hh => occupation_regular_at_length hd hk hh hg (occupation_successor_length hl hb hh))
        (fun _ => hrad)⟩
  · have hr : ¬k ≤ n-t := by omega
    have hz : scaledPoleValueTerm k n t d θ a=0 := by
      simp [scaledPoleValueTerm,cutoffWeight,hr]
    dsimp only
    change scaledPoleValueTerm k n t d θ a ≤ _ ∧ scaledRegularTerm k n t d θ a ≤ _
    rw [hz,scaledRegularTerm,if_neg h]
    by_cases hbM : b ≤ M
    · rw [if_pos hbM,if_pos hbM]
      exact ⟨mul_nonneg (mul_nonneg hp (abs_nonneg _)) hW,div_nonneg (mul_nonneg hv hW) hA.le⟩
    · rw [if_neg hbM,if_neg hbM]
      exact ⟨le_rfl,le_rfl⟩

#print axioms occupation_upper61
#print axioms occupation_row_caps
end OpenMathResearch.LongCycleExcedances

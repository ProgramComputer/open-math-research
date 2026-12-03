import OccupationKernel
import OccupationResidual

set_option autoImplicit false
noncomputable section
namespace OpenMathResearch.LongCycleExcedances
open Real Finset CycleProbability

/-- A supported total bin cannot exceed the actual size left after reserving
the indicated number of cutoff-length pieces. -/
theorem occupation_last_bin {k K n b t blocks : ℕ} (hk : 0 < k) (hK : 0 < K) (hKk : K ≤ k)
    {x : ℝ} (hn : (n:ℝ) ≤ x*k) (hs : k*b ≤ 5*t) (hslots : t+blocks*k ≤ n+1) :
    (b:ℝ) ≤ 5*(x-(blocks:ℝ)+1/(K:ℝ)) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hKR : (0:ℝ) < K := by exact_mod_cast hK
  have hs' : (k:ℝ)*b ≤ 5*(t:ℝ) := by exact_mod_cast hs
  have hslots' : (t:ℝ)+(blocks:ℝ)*k ≤ (n:ℝ)+1 := by exact_mod_cast hslots
  have h₁ : 1 ≤ (1/(K:ℝ))*(k:ℝ) := by
    rw [one_div_mul_eq_div]
    exact (one_le_div hKR).mpr (by exact_mod_cast hKk)
  apply (mul_le_mul_iff_left₀ hkR).mp
  linarith only [hs',hslots',hn,h₁]

theorem occupation_forced_length {n k t b : ℕ} {l : ℝ} (hk : 0 < k) (hkn : k ≤ n+1)
    (hl : l*(k:ℝ) ≤ n) (ht : 4*t ≤ k*b) (hs : k < n+1-k-t) :
    max 1 (l-1-(b:ℝ)/4)*(k:ℝ) < ((n+1-k-t:ℕ):ℝ) := by
  have htn : t ≤ n+1-k := by omega
  have h : (4:ℝ)*(t:ℝ) ≤ (k:ℝ)*b := by exact_mod_cast ht
  have hk' : (k:ℝ) < ((n+1-k-t:ℕ):ℝ) := by exact_mod_cast hs
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg k),max_lt_iff,one_mul]
  refine ⟨hk',?_⟩
  rw [Nat.cast_sub htn,Nat.cast_sub hkn,Nat.cast_add,Nat.cast_one]
  linarith only [h,hl]

theorem occupation_successor_length {n k t b : ℕ} {l : ℝ}
    (hl : l*(k:ℝ) ≤ n) (ht : 4*t ≤ k*b) (hs : k < n+1-t) :
    max 1 (l-(b:ℝ)/4)*(k:ℝ) < ((n+1-t:ℕ):ℝ) := by
  have htn : t ≤ n := by omega
  have hh := occupation_residual_geometry hl ht htn
  have hk' : (k:ℝ) < ((n+1-t:ℕ):ℝ) := by exact_mod_cast hs
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg k),max_lt_iff,one_mul]
  refine ⟨hk',?_⟩
  rw [Nat.cast_sub (by omega : t ≤ n+1),Nat.cast_add,Nat.cast_one]
  rw [Nat.cast_sub htn] at hh
  linarith only [hh]

def occupationRegWeight (g : ℝ) : ℝ :=
  if 2 ≤ g then 1/(2*(⌊g⌋₊.factorial:ℝ)) else 1/g

theorem occupation_regular_at_length {k s : ℕ} {d : ℕ → ℝ} (hd : Spec k d)
    (hk : 2 ≤ k) (hs : k < s) {g : ℝ} (hg : 0 < g) (hgs : g*(k:ℝ) < s) :
    (k:ℝ)^2*|numeratorDiff k d s| ≤ occupationRegWeight g := by
  unfold occupationRegWeight
  split
  next hg₂ =>
    have hj : 2 ≤ ⌊g⌋₊ := Nat.le_floor (by simpa using hg₂)
    have hjs : ⌊g⌋₊*k < s := by
      exact_mod_cast (mul_le_mul_of_nonneg_right (Nat.floor_le hg.le) (Nat.cast_nonneg (α:=ℝ) k)).trans_lt hgs
    exact occupation_regular_factorial hd hk hj hjs
  next => exact occupation_regular_reciprocal hd hk hs hg hgs.le

/-- The empty bin leaves the full angular load at the distinguished pole.
A nonempty bin spends load only in proportion to its degree. -/
theorem occupation_row_radial {n k e b t : ℕ} (he : 0 < e) (hek : 2*e ≤ k)
    {u x l θ : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (hS : 0 < sin θ)
    (hload : u ≤ (n:ℝ)*sin θ^2) (hl : l*(k:ℝ) ≤ n) (hX : (n:ℝ) ≤ x*k)
    (ht : 4*t ≤ k*b) (hs : k < n+1-t) (a : ℤ) :
    ‖primitiveAngularPole a θ‖^(n+1-t) ≤
      occupationKernel e u x (if b=0 then x else max 1 (l-(b:ℝ)/4)) (primitiveOddNumber a) := by
  by_cases hb : b=0
  · have ht₀ : t=0 := by rw [hb,Nat.mul_zero] at ht; omega
    subst t
    simp only [Nat.sub_zero,if_pos hb]
    apply occupation_kernel_of_load he (by omega) hx hu hx.le hS _ a
    have hn' : (n:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.le_succ n
    exact (mul_le_mul_of_nonneg_right (hload.trans (mul_le_mul_of_nonneg_right hn' (sq_nonneg _))) hx.le)
  · rw [if_neg hb]
    apply occupation_kernel_of_ratio he (by omega) hx hu
      (zero_le_one.trans (le_max_left ..)) hS hload hX (occupation_successor_length hl ht hs).le a

#print axioms occupation_last_bin
#print axioms occupation_forced_length
#print axioms occupation_regular_at_length
#print axioms occupation_row_radial
end OpenMathResearch.LongCycleExcedances

import JoinAngle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace RepositoryQuotientAudit
open Real OpenMathResearch.LongCycleExcedances

/-- Lower bound on the first middle rank without evaluating a real square root. -/
theorem projection_first_rank_lower {r n N : ℕ} (hn : N ≤ n)
    (hcert : 400*r^2 ≤ 49*N) : r+1 ≤ uniformJoinRank n+1 := by
  apply Nat.add_le_add_right
  unfold uniformJoinRank
  apply Nat.le_floor
  have h : (400:ℝ)*(r:ℝ)^2 ≤ 49*(n:ℝ) :=
    by exact_mod_cast hcert.trans (Nat.mul_le_mul_left 49 hn)
  have hs := sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have hpos : 0 ≤ (7/20:ℝ)*sqrt (n:ℝ) := by positivity
  apply le_of_sq_le_sq _ hpos
  nlinarith only [hs,h]

/-- Strict upper bound with a rational first-rank test rules out an entire
rectangle before the middle cells. -/
theorem projection_height_exclusion {n rank start lo top : ℕ} {θ s : ℝ}
    (hn : 0 < n) (hN : n ≤ top) (hs : 0 < s) (hrank : start ≤ rank)
    (hθ : (rank:ℝ)*π/(n:ℝ) ≤ θ) (hcot : θ ≤ π/s)
    (hlo : (lo:ℝ)/2 ≤ s) (hcert : 2*top < lo*start) : False := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr := (div_le_div_iff₀ hn' hs).mp (hθ.trans hcot)
  have hprod : (rank:ℝ)*s ≤ n := by
    apply (le_of_mul_le_mul_left (a:=π) _ pi_pos)
    linarith only [hr]
  have ha : (start:ℝ) ≤ rank := by exact_mod_cast hrank
  have hb : (n:ℝ) ≤ top := by exact_mod_cast hN
  have h := mul_le_mul ha hlo (by positivity) (Nat.cast_nonneg _)
  have h' : 2*(top:ℝ) < (lo:ℝ)*(start:ℝ) := by exact_mod_cast hcert
  linarith only [h,hprod,hb,h']

/-- A rectangular cutoff and height enclosure bounds the gamma-transport
radius power using an integer exponent. -/
theorem projection_radius_power {k K : ℕ} {s r lo P : ℝ} (hk : k ≤ K)
    (hlo : 0 < lo) (hs : lo ≤ s) (hr : 0 ≤ r) (hR : r^2=s^2+π^2)
    (hpi : π ≤ P) :
    (r/s)^(k-1) ≤ (1+(P/lo)^2)^(K/2) := by
  have hs₀ := hlo.trans_le hs
  have hπ := sq_pos_of_pos pi_pos
  have hrs : s ≤ r := le_of_sq_le_sq (by linarith only [hR,hπ]) hr
  have hratio : 1 ≤ r/s := (one_le_div hs₀).mpr hrs
  have hp : (π/s)^2 ≤ (P/lo)^2 :=
    pow_le_pow_left₀ (div_nonneg pi_pos.le hs₀.le)
      (div_le_div₀ (pi_pos.le.trans hpi) hpi hlo hs) _
  have he : (r/s)^2=1+(π/s)^2 := by
    rw [div_pow,div_pow,hR,add_div,div_self (sq_pos_of_pos hs₀).ne']
  calc
    _ ≤ (r/s)^(2*(K/2)) := pow_le_pow_right₀ hratio (by omega)
    _ = ((r/s)^2)^(K/2) := pow_mul ..
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (he.trans_le (add_le_add le_rfl hp)) _

#print axioms projection_first_rank_lower
#print axioms projection_height_exclusion
#print axioms projection_radius_power
end RepositoryQuotientAudit

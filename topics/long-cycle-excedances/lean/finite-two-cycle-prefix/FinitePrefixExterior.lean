import FinitePrefixIntervalSound
import IntermediateIntegerSeam
import RepositoryActualRationalPoint

set_option autoImplicit false

namespace RepositoryQuotientAudit
open Real Polynomial Set LongCycles OpenMathResearch.LongCycleExcedances
open FinitePrefix FiniteSigns

private theorem join_rank_of_squared_bounds {n h : ℕ}
    (hlo : 400*h^2 ≤ 49*n) (hhi : 49*n < 400*(h+1)^2) : uniformJoinRank n = h := by
  have hs := sq_sqrt (x:=(n:ℝ)) (Nat.cast_nonneg n)
  have hlo' : (400:ℝ)*(h:ℝ)^2 ≤ 49*(n:ℝ) := by exact_mod_cast hlo
  have hhi' : (49:ℝ)*(n:ℝ) < 400*((h:ℝ)+1)^2 := by exact_mod_cast hhi
  unfold uniformJoinRank
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor
  · apply (sq_le_sq₀ (Nat.cast_nonneg h) (by positivity)).mp
    nlinarith only [hlo',show ((7/20:ℝ)*sqrt n)^2 = (49/400:ℝ)*n by rw [mul_pow,hs]; ring]
  · apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hhi',show ((7/20:ℝ)*sqrt n)^2 = (49/400:ℝ)*n by rw [mul_pow,hs]; ring]

theorem finite_two_cycle_front_rank {n : ℕ} (hn : 192 ≤ n) (hN : n ≤ 250) :
    uniformJoinRank n = if n ≤ 204 then 4 else 5 := by
  split
  · apply join_rank_of_squared_bounds <;> omega
  · apply join_rank_of_squared_bounds <;> omega

private theorem dyadic_before_seam {n bits : ℕ} (hn : 144 ≤ n)
    (hc : 100*n ≤ 69*bits*(uniformJoinRank n+1)) :
    dyadicModulus 1 bits < exp (-exteriorIntegerSeamLog n) := by
  have h := (intermediate_integer_seam_geometry hn).2.2.2
  have hl : (69/100:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  have hc' : (100:ℝ)*(n:ℝ) ≤ 69*(bits:ℝ)*((uniformJoinRank n:ℝ)+1) := by exact_mod_cast hc
  have hd : (n:ℝ)/((uniformJoinRank n:ℝ)+1) ≤ (69/100:ℝ)*bits := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hc',show (69/100:ℝ)*bits*((uniformJoinRank n:ℝ)+1) =
      69*bits*((uniformJoinRank n:ℝ)+1)/100 by ring]
  have hb := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg bits : (0:ℝ) ≤ bits)
  have hlog : exteriorIntegerSeamLog n < (bits:ℝ)*log 2 := by
    linarith only [h,hd,hb]
  rw [dyadicModulus,Nat.cast_one,div_eq_mul_inv,one_mul,
    ← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,← Real.exp_neg]
  exact Real.exp_lt_exp.mpr (neg_lt_neg hlog)

private theorem dyadic_order {a ae b be : ℕ} (h : (a <<< be) < (b <<< ae)) :
    dyadicModulus a ae < dyadicModulus b be := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq] at h
  unfold dyadicModulus
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast h

private theorem one_window {n k a b bits : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (rank : ℕ) (p q : List ℕ)
    (hp : ∀ i < p.length, (coefficient p i:ℝ) = (canonicalReducedRow n k).coeff i)
    (hq : ∀ i < q.length, (coefficient q i:ℝ) = (canonicalReducedRow (n+1) k).coeff i)
    (hpos : 0 < a) (hord : a < b)
    (hL : intervalOK n p a a bits (odd rank) = true)
    (hR : intervalOK n p b b bits (!odd rank) = true)
    (hS : intervalOK (n+1) q a b bits (odd (rank+1)) = true) :
    ∃ r ∈ Icc (dyadicModulus a bits) (dyadicModulus b bits), (enumerator n k).eval (-r)=0 ∧
      0 < (-1:ℝ)^(rank+2)*(enumerator (n+1) k).eval (-r) := by
  let L := dyadicModulus a bits
  let U := dyadicModulus b bits
  let F := fun r : ℝ => FiniteSigns.sign (odd rank)*(canonicalReducedRow n k).eval (-r)
  have hpos' : 0 < L := div_pos (by exact_mod_cast hpos) (by positivity)
  have hor : L < U := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hord)
  have hleft : 0 < F L := original_sign_on_interval hk p hp a a bits _ hL ⟨le_rfl,le_rfl⟩
  have hright : F U < 0 := by
    have hright := original_sign_on_interval hk p hp b b bits _ hR ⟨le_rfl,le_rfl⟩
    have hsign : FiniteSigns.sign (!odd rank) = -FiniteSigns.sign (odd rank) := by
      cases odd rank <;> norm_num [FiniteSigns.sign]
    rw [hsign,neg_mul] at hright
    exact neg_pos.mp hright
  have hcont : ContinuousOn F (Icc L U) :=
    (continuous_const.mul ((canonicalReducedRow n k).continuous.comp continuous_neg)).continuousOn
  obtain ⟨r,hr,hzero⟩ := intermediate_value_Icc' hor.le hcont
    (show (0:ℝ) ∈ Icc (F U) (F L) from ⟨hright.le,hleft.le⟩)
  have hz : (canonicalReducedRow n k).eval (-r)=0 := by
    have hsign : FiniteSigns.sign (odd rank) ≠ 0 := by
      cases odd rank <;> norm_num [FiniteSigns.sign]
    exact (mul_eq_zero.mp hzero).resolve_left hsign
  have hsucc := original_sign_on_interval hk q hq a b bits _ hS hr
  rw [sign_odd] at hsucc
  have facP : enumerator n k = X * canonicalReducedRow n k := original_eq_X_mul_canonical n k hn hk
  have facQ : enumerator (n+1) k = X * canonicalReducedRow (n+1) k :=
    original_eq_X_mul_canonical (n+1) k (by omega) hk
  refine ⟨r,hr,by rw [facP,eval_mul,hz,mul_zero],?_⟩
  rw [facQ,eval_mul,eval_X]
  have he (qval : ℝ) : (-1:ℝ)^(rank+2)*(-r*qval) = r*((-1:ℝ)^(rank+1)*qval) := by
    rw [show rank+2=rank+1+1 by omega,pow_succ]
    ring
  rw [he]
  exact mul_pos (hpos'.trans_le hr.1) hsucc

/-- A short prefix per row suffices for the exterior root list, using the
successor sign over each entire window and a common strict seam bound. -/
theorem exterior_from_prefix_windows {n k h seamBits : ℕ} (hn : 144 ≤ n) (hk : 2 ≤ k)
    (hRank : uniformJoinRank n = h) (hSeam : 100*n ≤ 69*seamBits*(h+1))
    (p q : List ℕ)
    (hp : ∀ i < p.length, (coefficient p i:ℝ) = (canonicalReducedRow n k).coeff i)
    (hq : ∀ i < q.length, (coefficient q i:ℝ) = (canonicalReducedRow (n+1) k).coeff i)
    (a b bits : Fin h → ℕ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hord : ∀ i j, i < j → (b i <<< bits j) < (a j <<< bits i))
    (hcap : ∀ i, (b i <<< seamBits) < (1 <<< bits i))
    (hL : ∀ i, intervalOK n p (a i) (a i) (bits i) (odd i.val) = true)
    (hR : ∀ i, intervalOK n p (b i) (b i) (bits i) (!odd i.val) = true)
    (hS : ∀ i, intervalOK (n+1) q (a i) (b i) (bits i) (odd (i.val+1)) = true) :
    ∃ f : Fin (uniformJoinRank n) → ℝ, StrictMono f ∧ ∀ i,
      0 < f i ∧ f i < exp (-exteriorIntegerSeamLog n) ∧ (enumerator n k).eval (-f i)=0 ∧
      0 < (-1:ℝ)^(i.val+2)*(enumerator (n+1) k).eval (-f i) := by
  have hc := dyadic_before_seam hn (by rw [hRank]; exact hSeam)
  subst h
  have roots (i : Fin (uniformJoinRank n)) := one_window hk (by omega : 0<n) i.val p q hp hq
    (ha i) (hab i) (hL i) (hR i) (hS i)
  choose f hf hP hQ using roots
  refine ⟨f,?_,fun i => ⟨?_,?_,hP i,hQ i⟩⟩
  · intro i j hij
    exact (hf i).2.trans_lt ((dyadic_order (hord i j hij)).trans_le (hf j).1)
  · exact (div_pos (by exact_mod_cast ha i) (by positivity) : 0 < dyadicModulus (a i) (bits i)).trans_le (hf i).1
  · exact (hf i).2.trans_lt ((dyadic_order (hcap i)).trans hc)

#print axioms exterior_from_prefix_windows
end RepositoryQuotientAudit

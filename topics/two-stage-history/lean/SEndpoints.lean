import SFixed
import SExpansion
import SHigh
import SLow

/-!
# The span of the nodes

All active nodes lie in [r, l r] after scaling. Multiplying a square by
the distance from either endpoint gives a nonnegative test at every node.
Using different squares at the two ends eliminates the unknown radius.
-/

noncomputable section
namespace Threshold
open Polynomial Lag

variable {r : ℝ} {k l m : ℕ} {w : Fin k → ℝ} {H : ℝ[X]}

lemma SharpGrid.endpoints (g : SharpGrid r (2*m-1+1) k w H)
    (hm : 1 ≤ m) (h : Feasible 2 l (2*m-1) r) (c : ℕ → ℝ) (hc : c m = 0) :
    r * sizeForm m c ≤ stepForm m c ∧ stepForm m c ≤ (r * l) * sizeForm m c := by
  have he : Even (2*m-1+1) := by rw [Nat.even_iff]; omega
  have hd : (series r c m).natDegree ≤ m-1 := by
    have h' := series_deg r c (m-1)
    rwa [Nat.sub_add_cancel hm] at h'
  let q := series r c m ^ 2
  have hdq : q.natDegree ≤ 2*(m-1) := by
    dsimp [q]
    rw [natDegree_pow]
    omega
  have hs : M r q = sizeForm m c := series_size g.positive c m
  have ht : M r (Y r * q) = stepForm m c := series_step g.positive c m hc
  have hy : (Y r * q).natDegree ≤ 2*m-1 := by
    apply natDegree_mul_le.trans
    have : (Y r).natDegree ≤ 1 := by
      apply natDegree_mul_le.trans
      rw [natDegree_C,natDegree_X]
    omega
  have ha (a : ℝ) : (C a * q).natDegree ≤ 2*m-1 :=
    (natDegree_C_mul_le _ _).trans (by omega)
  have hq (x : ℝ) : 0 ≤ q.eval x := by
    dsimp [q]
    rw [eval_pow]
    exact sq_nonneg _
  constructor
  · rw [← ht,← hs,← M_C,← sub_nonneg,← M_sub]
    refine g.two_rule he h _ ((natDegree_sub_le _ _).trans (max_le hy (ha r))) ?_
    intro i hi _
    rw [eval_sub,eval_mul,eval_mul,eval_C,Y,eval_mul,eval_C,eval_X,← sub_mul]
    apply mul_nonneg _ (hq _)
    exact sub_nonneg.mpr (le_mul_of_one_le_right g.positive.le (by exact_mod_cast hi))
  · rw [← ht,← hs,← M_C,← sub_nonneg,← M_sub]
    refine g.two_rule he h _ ((natDegree_sub_le _ _).trans (max_le (ha _) hy)) ?_
    intro i _ hi
    rw [eval_sub,eval_mul,eval_mul,eval_C,Y,eval_mul,eval_C,eval_X,← sub_mul]
    apply mul_nonneg _ (hq _)
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) g.positive.le)

theorem SharpGrid.history_bound (g : SharpGrid r (2*m-1+1) k w H)
    (hm : 256 ≤ m) (h : Feasible 2 l (2*m-1) r) : 25 * m^2 < 24 * l := by
  obtain ⟨a,ha,hsa,hta⟩ := low_trial m hm
  obtain ⟨b,hb,hsb,htb⟩ := high_trial m hm
  have hlo := (g.endpoints (by omega) h a ha).1
  have hhi := (g.endpoints (by omega) h b hb).2
  have hr : 13 * m * r < 48 := by
    apply lt_of_mul_lt_mul_right _ hsa.le
    rw [mul_assoc]
    have hp : 0 ≤ (13:ℝ)*m := by positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlo hp) hta
  have hl : 50 * m < 13 * (r * l) := by
    apply lt_of_mul_lt_mul_right _ hsb.le
    rw [mul_assoc (13:ℝ)]
    exact lt_of_lt_of_le htb (mul_le_mul_of_nonneg_left hhi (by norm_num))
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hml := mul_lt_mul_of_pos_left hl hm'
  have hrl := mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg l)
  have : 25 * (m:ℝ)^2 < 24 * l := by linarith only [hml,hrl]
  exact_mod_cast this

end Threshold

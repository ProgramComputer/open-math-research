import ScalarQuestion
import ScalarLoss
import ScalarStep
import ScalarGrowth
import ScalarSpectral

/-! Induct on time, keeping a bound for every extra number of mixing blocks.
The auxiliary reserve pays for the future cost of today's disagreement. -/
namespace Gossip
open scoped Matrix
noncomputable section

variable {N : ℕ} [NeZero N] {M : Mat N} {l : Stream N} {c : Feedback N} {e : ℝ}

def total (c : Feedback N) (t : ℕ) := ∑ j ∈ Finset.range t, avg (c j)

def reserve (c : Feedback N) : ℕ → ℝ
  | 0 => 0
  | t+1 => reserve c t / 2 + gap t (total c t) (avg (c t)) / 6

theorem total_bound (hl : Legal M e l c) (t : ℕ) : |total c t| ≤ t := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    rw [total,Finset.sum_range_succ]
    exact added ih (avg_abs (feedback_abs hl t))

theorem reserve_nonneg (hl : Legal M e l c) (t : ℕ) : 0 ≤ reserve c t := by
  induction t with
  | zero => simp [reserve]
  | succ t ih =>
    rw [reserve]
    have := gap_nonneg t (total_bound hl t) (avg_abs (feedback_abs hl t))
    positivity

theorem tracking (hm : Stoch M) (hc : Close M) (hl : Legal M e l c)
    (t k : ℕ) (i : Fin N) :
    |((M^k) *ᵥ state M c t) i| ≤ t ∧
    |h t (((M^k) *ᵥ state M c t) i) - h t (total c t)| ≤
      (1/1024 : ℝ)^k * reserve c t := by
  induction t generalizing k with
  | zero => simp [state,total,reserve]
  | succ t ih =>
    rw [state, Matrix.mulVec_mulVec, ← pow_succ, Matrix.mulVec_add, Pi.add_apply,
      show total c (t+1) = total c t + avg (c t) by rw [total,Finset.sum_range_succ]; rfl]
    obtain ⟨hx,hprev⟩ := ih (k+1)
    obtain ⟨hz,hd⟩ := damp hm hc (feedback_abs hl t) k i
    have hs := total_bound hl t
    have ha := avg_abs (feedback_abs hl t)
    have L := local_step t hs ha hz (by positivity) hd
    have P := (transport t hx hs hz).trans
      (mul_le_mul_of_nonneg_left hprev (by norm_num))
    refine ⟨added hx hz, (abs_sub_le _ (h (t+1) (total c t + ((M^(k+1)) *ᵥ c t) i)) _).trans
      ((add_le_add P L).trans ?_)⟩
    rw [reserve, pow_succ]
    have pk : 0 ≤ (1/1024:ℝ)^k := by positivity
    linarith only [mul_nonneg pk (gap_nonneg t hs ha),mul_nonneg pk (reserve_nonneg hl t)]

theorem finite_bound (hm : Stoch M) (hc : Close M) (he : 0 < e)
    (hl : Legal M e l c) (u : ℝ) (T : ℕ) :
    regret M e u l c T + 6*e*reserve c T ≤ e + u * total c T - e * F T (total c T) := by
  induction T with
  | zero => simp [regret,total,reserve,F_zero]
  | succ t ih =>
    have H : ∀ i, |play M e c t i - e*h t (total c t)| ≤ e * reserve c t := by
      intro i
      rw [play,← mul_sub,abs_mul,abs_of_pos he]
      apply mul_le_mul_of_nonneg_left _ he.le
      simpa using (tracking hm hc hl t 0 i).2
    have hr := round_cost hl t u _ _ H
    rw [regret,Finset.sum_range_succ, reserve, gap,
      show total c (t+1) = total c t + avg (c t) by rw [total,Finset.sum_range_succ]; rfl]
    unfold regret at ih
    linarith only [ih,hr]

theorem resolution : FixedNetworkQuestion := by
  intro N _ W hw hs
  obtain ⟨q,hq,hc⟩ := budget W hw hs
  refine ⟨q,hq,?_⟩
  intro e u he δ hδ
  obtain ⟨T₀,ht⟩ := sublinear e u δ he hδ
  refine ⟨T₀,?_⟩
  intro T hT l c hl
  have R := finite_bound (stoch_pow hw q) hc he hl u T
  have p := reserve_nonneg hl T
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 6*e*reserve c T)).trans
    (R.trans (ht T hT _ (total_bound hl T)))

#print axioms resolution

end
end Gossip

import RValue

/-! At each slot the lowest continuation forces a purchase cap.
Buying that cap cannot leave less future energy than any winning rule. -/
noncomputable section
namespace Recharge

variable {p : Box} {d : Path} {c u v a b : ℝ} {g : Goal}

lemma cap_bound (hc : 1 ≤ c) : Bound g c u v a ↔ a ≤ cap g c u v := by
  cases g with
  | cost => rfl
  | saving =>
    have cp : 0 < c := zero_lt_one.trans_le hc
    change u - v ≤ c * (u - a) ↔ a ≤ u - (u - v) / c
    rw [le_sub_comm, div_le_iff₀ cp, mul_comm c]

lemma cap_mono (g : Goal) (hc : 1 ≤ c) (hu : u ≤ a) (hv : v ≤ b) :
    cap g c u v ≤ cap g c a b := by
  have cp : 0 < c := zero_lt_one.trans_le hc
  cases g with
  | cost => exact mul_le_mul_of_nonneg_left hv cp.le
  | saving =>
    simp only [cap]
    field_simp
    linarith only [hv,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu)]

lemma le_cap (g : Goal) (hc : 1 ≤ c) (hv : 0 ≤ v) (hu : v ≤ u) : v ≤ cap g c u v := by
  cases g with
  | cost => exact le_mul_of_one_le_left hv hc
  | saving => exact (cap_bound hc).mp (le_mul_of_one_le_left (sub_nonneg.mpr hu) hc)

def lowV (p : Box) (d : Path) (i : ℕ) : ℝ := optimum p (finish p d i)
def lowD (p : Box) (d : Path) (i : ℕ) : ℝ := peak (finish p d i) p.n

lemma lowV_le (g : Goal) (hc : 1 ≤ c) (p : Box) (d : Path) (i : ℕ) :
    lowV p d i ≤ policy p g c d i :=
  le_cap g hc (opt_nn _ _) (opt_le_peak _ _)

lemma cap_nn (g : Goal) (hc : 1 ≤ c) (p : Box) (d : Path) (i : ℕ) :
    0 ≤ policy p g c d i := (opt_nn p (finish p d i)).trans (lowV_le g hc p d i)

lemma cap_rates (g : Goal) (hc : 1 ≤ c) (p : Box) (d : Path) (i : ℕ) (hi : i < p.n) :
    d i - policy p g c d i ≤ p.release i ∧ d i - policy p g c d i ≤ p.B := by
  have h := (slot_limits (opt_feasible p (finish p d i)) hi).2
  have eq : finish p d i i = d i := by simp [finish]
  rw [eq] at h
  have hm := sub_le_sub_left (lowV_le g hc p d i) (d i)
  exact ⟨hm.trans h.1,hm.trans h.2⟩

lemma cap_performance (hc : 1 ≤ c) (hd : Allowed p d)
    (hf : Feasible p d (policy p g c d)) : Performs p g c (policy p g c) d := by
  refine ⟨hf,(cap_bound hc).mpr (peak_le.mpr ⟨(opt_nn p d).trans
    (le_cap g hc (opt_nn p d) (opt_le_peak p d)), fun i _ =>
    cap_mono g hc (peak_mono (finish_le hd i)) (opt_mono p (finish_le hd i))⟩)⟩


lemma chain_feasible (hd : Allowed p d) (h : Chain p g d c) :
    Feasible p d (policy p g c d) := by
  obtain ⟨hc,A,ha,h⟩ := h
  obtain ⟨k,hk⟩ : ∃ k, p.n = k+1 := Nat.exists_eq_succ_of_ne_zero p.horizon.ne'
  have last : k < p.n := by omega
  have hq := (h k last).1
  refine feasible_mono hq (fun j hj => ?_) (fun i hi => ?_)
  · simp [finish,show j ≤ k by omega]
  · have ee : A (finish p d k) i = A (finish p d i) i := by
      apply ha _ _ (finish_allowed hd k) (finish_allowed hd i) i hi
      intro j hj
      simp [finish,hj, show j ≤ k by omega]
    rw [ee]
    exact (peak_at _ hi).trans ((cap_bound hc).mp (h i hi).2)

lemma wins_chain (hd : Allowed p d) (h : Possible p g c) : Chain p g d c := by
  obtain ⟨A,hc,ha,h⟩ := h
  exact ⟨hc,A,ha,fun i _ => h _ (finish_allowed hd i)⟩

lemma greedy_iff (p : Box) (g : Goal) (c : ℝ) :
    Possible p g c ↔ Wins p g c (policy p g c) := by
  refine ⟨fun h => ?_,fun h => ⟨_,h⟩⟩
  have hc := (wins_chain (lower_allowed p) h).1
  exact ⟨hc,policy_causal p g c,fun _ hd =>
    cap_performance hc hd (chain_feasible hd (wins_chain hd h))⟩

end Recharge

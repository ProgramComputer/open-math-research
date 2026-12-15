import RmDynLoad
import RmDynGreedy
import RmLPAvg

noncomputable section
namespace Reuse.Instance
open scoped Classical
variable {V R : Type} {n : ℕ} [Fintype V] [LinearOrder V] [Fintype R]
  (I : Instance V n) (D : RankKit R)

/-- A higher priority resource actually took the slot. -/
def prior (r : V → R) (ω : Table V n) (v : V) (t : Fin n) : Prop :=
  ∃ w, D.before I.c r w v ∧ I.greedy D r ω w t

theorem prefix_marginal (u : V) (r s : V → R) (v : V) (t : Fin n)
    (hr : ∀ w, w ≠ u → r w = s w)
    (h : D.before I.c r v u) (k : D.before I.c s v u) :
    I.marginal (I.greedy D r) v t = I.marginal (I.greedy D s) v t := by
  unfold marginal
  apply congrArg I.table.avg
  funext ω
  exact congrArg atom (propext (I.prefix_fixed D r s ω ω u hr (fun _ _ => rfl) v t h k))

omit [Fintype V] in
theorem prior_update (r : V → R) (ω : Table V n) (v : V) (t : Fin n)
    (x : Fin n → Fin (n+1)) :
    I.prior D r (Function.update ω v x) v t ↔ I.prior D r ω v t := by
  refine exists_congr fun w => and_congr_right fun h => ?_
  exact I.prefix_fixed D r r _ _ v (fun _ _ => rfl)
    (fun _ hw => Function.update_of_ne hw _ _) w t h h

theorem prior_avg (r : V → R) (v : V) (t : Fin n) :
    I.table.avg (fun ω => atom (I.prior D r ω v t)) =
      D.pre I.c (fun s => I.marginal (I.greedy D s)) r v t := by
  have eq (ω : Table V n) : atom (I.prior D r ω v t) =
      ∑ w, atom (D.before I.c r w v ∧ I.greedy D r ω w t) := by
    symm
    exact atom_sum _ (fun a b ha hb => (I.greedy_valid D r).one ω a b t ha.2 hb.2)
  simp only [eq, Law.avg_sum, RankKit.pre]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : D.before I.c r w v
  · simp [atom,h,marginal]
  · simp [atom,h,Law.avg_const]

theorem local_fill (r : V → R) (ω : Table V n) (v : V) (t : Fin n)
    (hc : I.compatible v t) (hs : ¬ I.prior D r ω v t) :
    load (I.p v).p (I.localMarg (I.greedy D r) v ω) t = 1 := by
  rw [I.local_load _ (I.greedy_valid D r)]
  have hh (x : Fin n → Fin (n+1)) : I.greedy D r (Function.update ω v x) v t ∨
      busy (I.greedy D r) (Function.update ω v x) v t := by
    by_cases hb : busy (I.greedy D r) (Function.update ω v x) v t
    · exact Or.inr hb
    · exact Or.inl (I.scan_fills D r _ v t ⟨hc,hb⟩ (fun h => hs ((I.prior_update D r ω v t x).mp h)))
  simp only [atom, hh, ite_true, Law.avg_const]

theorem compare_row (r : V → R) (v : V) (h : Fin n → ℝ)
    (hn : ∀ t, 0 ≤ h t) (hf : ∀ t, load (I.p v).p h t ≤ 1)
    (hc : ∀ t, h t ≠ 0 → I.compatible v t) :
    ∑ t, h t * (1 - D.pre I.c (fun s => I.marginal (I.greedy D s)) r v t)
    ≤ ∑ t, I.marginal (I.greedy D r) v t := by
  have he (ω : Table V n) :
      ∑ t, h t * (1 - atom (I.prior D r ω v t))
      ≤ ∑ t, I.localMarg (I.greedy D r) v ω t := by
    refine scan_mask (I.p v).p _ h (fun t => 1 - atom (I.prior D r ω v t))
      (I.p v).nn (I.p v).norm (fun t => (I.row v).avg_nn (fun _ => atom_nn _)) hn hf
      (fun t => sub_nonneg.mpr (atom_le _)) (fun t => sub_le_self _ (atom_nn _)) ?_
    intro t ht hs
    refine I.local_fill D r ω v t (hc t ht) fun hp => hs ?_
    simp [atom,hp]
  have av := I.table.avg_mono he
  simp only [Law.avg_sum, Law.avg_mul, Law.avg_sub, Law.avg_const, I.prior_avg] at av
  simpa only [marginal_local] using av

theorem profile_lp (z : V → Fin n → ℝ)
    (zn : ∀ v t, 0 ≤ z v t) (zc : ∀ v t, ¬ I.compatible v t → z v t = 0)
    (zs : ∀ t, ∑ v, z v t ≤ 1) (zl : ∀ v t, load (I.p v).p (z v) t ≤ 1) :
    Profile D I.c z (fun r => I.marginal (I.greedy D r)) := by
  refine ⟨I.cn, zn, fun r => I.marginal_nn (I.greedy D r),
    zs, fun r => I.marginal_sum _ (I.greedy_valid D r),
    I.prefix_marginal D, ?_⟩
  intro r v h hn hh
  apply I.compare_row D r v h hn
  · intro t
    rcases hh with a|a
    · exact (load_mono (I.p v).p h _ (I.p v).nn a t).trans (zl v t)
    · exact (load_mono (I.p v).p h _ (I.p v).nn a t).trans
        (load_av D (I.p v).p (fun s => I.marginal (I.greedy D s) v)
          (fun s => I.feasible _ (I.greedy_valid D s) v) t)
  · intro t ne
    by_contra bad
    apply ne
    refine le_antisymm ?_ (hn t)
    rcases hh with a|a
    · exact (a t).trans_eq (zc v t bad)
    · have he (s : V → R) : I.marginal (I.greedy D s) v t = 0 :=
        I.marginal_zero _ (I.greedy_valid D s) v t bad
      simpa only [he,D.av_const] using a t

theorem profile (P : Assign V n) (hp : I.Valid P) :
    Profile D I.c (I.marginal P) (fun r => I.marginal (I.greedy D r)) :=
  I.profile_lp D _ (I.marginal_nn P) (I.marginal_zero P hp)
    (I.marginal_sum P hp) (I.feasible P hp)

end Reuse.Instance

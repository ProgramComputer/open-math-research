import RmQuestion
import RmDynProfile
import RmDynRaw
import RmBound
import RmRanks

namespace Reuse

theorem Instance.against_lp {V R : Type} [Fintype V] [LinearOrder V] [Fintype R] {n : ℕ}
    (I : Instance V n) (D : RankKit R) (z : V → Fin n → ℝ)
    (zn : ∀ v t, 0 ≤ z v t) (zc : ∀ v t, ¬ I.compatible v t → z v t = 0)
    (zs : ∀ t, ∑ v, z v t ≤ 1) (zl : ∀ v t, load (I.p v).p (z v) t ≤ 1) :
    (1/2 + D.eps/100) * reward I.c z ≤
    D.av (fun r => I.table.avg (I.payoff (I.greedy D r))) := by
  simp only [I.expected_reward]
  exact (I.profile_lp D z zn zc zs zl).competitive

/-- One rank law and a positive constant work simultaneously for all instances. -/
theorem resolution : SampleFree := by
  obtain ⟨m,⟨D⟩⟩ := rank_exists
  refine ⟨m,D,D.eps/100,div_pos D.eps_pos (by norm_num),rfl,?_⟩
  intro V _ _ n I
  refine ⟨I.run_admissible D,fun J => I.run_online J D,?_,I.greedy_valid D,?_,I.against_lp D⟩
  · intro L P hp
    obtain ⟨hn,hc,hs,hl⟩ := L.raw_feasible P hp
    simp only [L.project]
    exact I.against_lp D (L.visits P) hn hc hs hl
  · intro P hp
    simp only [I.expected_reward]
    exact (I.profile D P hp).competitive

#print axioms resolution
end Reuse

import RmRaw
import RmLPBase

/-!
Statement of the weighted, sample-free problem of Bei, Tang and Wu
(section 6 of arXiv:2610.01993v1), with a stronger occupancy bound.
All laws are inputs to evaluation. A single private rank law works for
every finite resource set, every horizon and every instance.
-/
noncomputable section
namespace Reuse

def SampleFree : Prop :=
  ∃ (m : ℕ) (D : RankKit (Fin m)) (δ : ℝ), 0 < δ ∧ δ = 1 / (D.K * D.K) / 100 ∧
  ∀ (V : Type) [Fintype V] [LinearOrder V] (n : ℕ) (I : Instance V n),
    (∀ r, Admissible I (I.run D r)) ∧
    (∀ (J : Instance V n) (r : V → Fin m) (ω η : Raw V n) (t : Fin n),
      I.c = J.c →
      (∀ v s, s ≤ t → (I.compatible v s ↔ J.compatible v s)) →
      (∀ v s, s < t → I.run D r ω v s → ω v s = η v s) →
      ∀ v, I.run D r ω v t ↔ J.run D r η v t) ∧
    (∀ (L : RawLaw I) (P : Plan V n), Admissible I P →
      (1/2 + δ) * L.earned P ≤ D.av (fun r => L.earned (I.run D r))) ∧
    (∀ r, I.Valid (I.greedy D r)) ∧
    (∀ P : Assign V n, I.Valid P →
      (1/2 + δ) * I.table.avg (I.payoff P) ≤
        D.av (fun r => I.table.avg (I.payoff (I.greedy D r)))) ∧
    (∀ z : V → Fin n → ℝ, (∀ v t, 0 ≤ z v t) →
      (∀ v t, ¬ I.compatible v t → z v t = 0) →
      (∀ t, ∑ v, z v t ≤ 1) →
      (∀ v t, load (I.p v).p (z v) t ≤ 1) →
      (1/2 + δ) * reward I.c z ≤
        D.av (fun r => I.table.avg (I.payoff (I.greedy D r))))

end Reuse

import RmProjection
import RmDynGreedy
import RmLPBase

/-! The benchmark sees its complete past durations. Only the current use's
availability test is reduced to a finite set of duration categories. -/
noncomputable section
namespace Reuse
open scoped Classical
variable {V : Type} {n : ℕ}

private theorem busy_cap (ω : Raw V n) (v : V) (s t : Fin n) :
    t.val ≤ s.val + (cap ω v s).val ↔ t.val ≤ s.val + ω v s := by
  change t.val ≤ s.val + min n (ω v s) ↔ _
  omega

namespace Instance
variable {R : Type} [Fintype R] [LinearOrder V] (I : Instance V n)

/-- Past assignments are the only observed duration cells. Neither laws nor
future request information can distinguish these executions at t. -/
theorem run_online (J : Instance V n) (D : RankKit R) (r : V → R)
    (ω η : Raw V n) (t : Fin n) (hc : I.c = J.c)
    (hcpt : ∀ v s, s ≤ t → (I.compatible v s ↔ J.compatible v s))
    (hobs : ∀ v s, s < t → I.run D r ω v s → ω v s = η v s)
    (v : V) : I.run D r ω v t ↔ J.run D r η v t :=
  I.online J D r (cap ω) (cap η) t hc hcpt
    (fun w s hs h => congrArg (clip n) (hobs w s hs h)) v

theorem run_admissible (D : RankKit R) (r : V → R) : Admissible I (I.run D r) := by
  have hp := I.greedy_valid D r
  refine ⟨fun ω => hp.comp (cap ω), fun ω => hp.one (cap ω), ?_,
    fun ω η t => I.run_online I D r ω η t rfl (fun _ _ _ => Iff.rfl)⟩
  rintro ω v t h ⟨s,hs,hp',hbusy⟩
  exact hp.free (cap ω) v t h ⟨s,hs,hp',(busy_cap ω v s t).mpr hbusy⟩
end Instance

namespace RawLaw
variable {I : Instance V n} (L : RawLaw I)

private theorem pr_le (E : Raw V n → Prop) : L.pr E ≤ 1 := by
  have he := L.union E (fun ω => ¬ E ω) (fun _ h k => k h)
  have eq : (fun ω => E ω ∨ ¬ E ω) = (fun _ => True) :=
    funext fun ω => propext (iff_true_intro (Classical.em (E ω)))
  rw [eq,L.total] at he
  linarith [L.nn (fun ω => ¬ E ω)]

/-- Partition according to the duration at s, using causality to obtain freshness. -/
private theorem busy_mass (P : Plan V n) (hp : Admissible I P) (v : V) (s t : Fin n) :
    L.pr (fun ω => s < t ∧ P ω v s ∧ t.val ≤ s.val + ω v s) =
    L.visits P v s * tail (I.p v).p s t := by
  let E := fun (d : Fin (n+1)) (ω : Raw V n) =>
    (s < t ∧ t.val ≤ s.val + d.val) ∧ (P ω v s ∧ cap ω v s = d)
  have eq : (fun ω => s < t ∧ P ω v s ∧ t.val ≤ s.val + ω v s) =
      (fun ω => ∃ d, E d ω) := by
    funext ω
    apply propext
    constructor
    · rintro ⟨hs,ha,hb⟩
      exact ⟨cap ω v s,⟨hs,(busy_cap ω v s t).mpr hb⟩,ha,rfl⟩
    · rintro ⟨d,⟨hs,hb⟩,ha,rfl⟩
      exact ⟨hs,ha,(busy_cap ω v s t).mp hb⟩
  have indep := L.fresh v s (fun ω => P ω v s)
    (fun ω η hh => hp.causal ω η s (fun w i hi _ => hh w i (Or.inr hi.ne)) v)
  rw [eq,L.disjoint_sum E (fun _ _ _ h k => h.2.2.symm.trans k.2.2)]
  unfold tail
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases c : s < t ∧ t.val ≤ s.val + d.val
  · simpa [E, c, visits] using indep d
  · simp [E,c,L.empty]

private theorem raw_load (P : Plan V n) (hp : Admissible I P) (v : V) (t : Fin n) :
    load (I.p v).p (L.visits P v) t ≤ 1 := by
  let E := fun (s : Fin n) (ω : Raw V n) =>
    s < t ∧ P ω v s ∧ t.val ≤ s.val + ω v s
  have disj (ω : Raw V n) (s r : Fin n) (hs : E s ω) (hr : E r ω) : s = r := by
    rcases lt_trichotomy s r with sr|sr|sr
    · exact False.elim (hp.free ω v r hr.2.1 ⟨s,sr,hs.2.1,
        le_trans (show r.val ≤ t.val from hr.1.le) hs.2.2⟩)
    · exact sr
    · exact False.elim (hp.free ω v s hs.2.1 ⟨r,sr,hr.2.1,
        le_trans (show s.val ≤ t.val from hs.1.le) hr.2.2⟩)
  have hu := L.union (fun ω => P ω v t) (fun ω => ∃ s, E s ω) (fun ω => hp.free ω v t)
  rw [L.disjoint_sum E disj] at hu
  have hb := L.pr_le (fun ω => P ω v t ∨ ∃ s, E s ω)
  rw [hu] at hb
  simpa only [E,L.busy_mass P hp,load,visits] using hb

theorem raw_feasible [Fintype V] (P : Plan V n) (hp : Admissible I P) :
    (∀ v t, 0 ≤ L.visits P v t) ∧
    (∀ v t, ¬ I.compatible v t → L.visits P v t = 0) ∧
    (∀ t, ∑ v, L.visits P v t ≤ 1) ∧
    (∀ v t, load (I.p v).p (L.visits P v) t ≤ 1) := by
  refine ⟨fun _ _ => L.nn _, ?_, ?_, L.raw_load P hp⟩
  · intro v t h
    have hz (ω : Raw V n) : ¬ P ω v t := fun a => h (hp.comp ω v t a)
    simp only [visits, hz, L.empty]
  · intro t
    have he := L.disjoint_sum (fun v ω => P ω v t) (fun ω v w => hp.one ω v w t)
    exact he ▸ L.pr_le (fun ω => ∃ v, P ω v t)
end RawLaw
end Reuse

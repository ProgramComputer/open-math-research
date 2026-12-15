import RmDynLaw
import RmLPBase

noncomputable section
namespace Reuse.Instance
open scoped Classical
variable {V : Type} {n : ℕ} (I : Instance V n)

/-- Each earlier use whose duration still runs at t is disjoint from every other
such use, and from an assignment at t. -/
theorem occupied (P : Assign V n) (hp : I.Valid P) (v : V) (ω : Table V n) (t : Fin n) :
    atom (P ω v t ∨ busy P ω v t) =
    atom (P ω v t) +
      ∑ s, atom (P ω v s) * atom (s < t ∧ t.val ≤ s.val + (ω v s).val) := by
  let f := fun s : Fin n => s < t ∧ P ω v s ∧ t.val ≤ s.val + (ω v s).val
  have unique (s r : Fin n) (hs : f s) (hr : f r) : s = r := by
    rcases lt_trichotomy s r with sr|sr|sr
    · exact False.elim (hp.free ω v r hr.2.1 ⟨s,sr,hs.2.1,
        le_trans (show r.val ≤ t.val from hr.1.le) hs.2.2⟩)
    · exact sr
    · exact False.elim (hp.free ω v s hs.2.1 ⟨r,sr,hr.2.1,
        le_trans (show s.val ≤ t.val from hs.1.le) hr.2.2⟩)
  have eq (s : Fin n) :
      atom (P ω v s) * atom (s < t ∧ t.val ≤ s.val + (ω v s).val) = atom (f s) := by
    by_cases h : P ω v s <;> simp [atom,f,h]
  simp only [eq, atom_sum f unique]
  change _ = atom (P ω v t) + atom (busy P ω v t)
  by_cases h : P ω v t
  · simp [atom,h,hp.free ω v t h]
  · simp [atom,h]

variable [LinearOrder V]

/-- A decision does not depend on the entry drawn at that slot. -/
theorem one_cell (P : Assign V n) (hp : I.Valid P) (v : V) (ω : Table V n)
    (s : Fin n) (x : Fin n → Fin (n+1)) (d : Fin (n+1)) :
    atom (P (Function.update ω v (Function.update x s d)) v s) =
    atom (P (Function.update ω v x) v s) := by
  apply congrArg atom
  apply propext
  refine hp.causal _ _ _ ?_ _
  intro w j hj _
  by_cases h : w = v
  · subst w
    simp only [Function.update_self,Function.update_of_ne hj.ne]
  · simp only [Function.update_of_ne h]

/-- Conditional on all other rows, first average the one cell at s. -/
theorem one_tail (P : Assign V n) (hp : I.Valid P) (v : V) (ω : Table V n)
    (s t : Fin n) :
    (I.row v).avg (fun x =>
      atom (P (Function.update ω v x) v s) * atom (s < t ∧ t.val ≤ s.val + (x s).val)) =
    I.localMarg P v ω s * tail (I.p v).p s t := by
  have a : (I.p v).avg (fun d => atom (s < t ∧ t.val ≤ s.val + d.val)) =
      tail (I.p v).p s t := by
    unfold Law.avg tail atom
    apply Finset.sum_congr rfl
    intro d _
    by_cases e : s < t ∧ t.val ≤ s.val + d.val <;> simp [e]
  rw [← a]
  exact Law.avg_fresh (fun _ => I.p v) s (fun x => atom (P (Function.update ω v x) v s))
    (fun d => atom (s < t ∧ t.val ≤ s.val + d.val)) (I.one_cell P hp v ω s)

theorem local_load (P : Assign V n) (hp : I.Valid P) (v : V) (ω : Table V n)
    (t : Fin n) :
    load (I.p v).p (I.localMarg P v ω) t =
    (I.row v).avg (fun x => atom (P (Function.update ω v x) v t ∨
      busy P (Function.update ω v x) v t)) := by
  simp only [load, I.occupied P hp, Function.update_self, Law.avg_add, Law.avg_sum,
    I.one_tail P hp]
  rfl

variable [Fintype V]

theorem feasible (P : Assign V n) (hp : I.Valid P) (v : V) (t : Fin n) :
    load (I.p v).p (I.marginal P v) t ≤ 1 := by
  have h : load (I.p v).p (I.marginal P v) t =
      I.table.avg (fun ω => load (I.p v).p (I.localMarg P v ω) t) := by
    simp only [load, marginal_local, Law.avg_add, Law.avg_sum, Law.avg_mul']
  rw [h, ← I.table.avg_const 1]
  refine I.table.avg_mono fun ω => ?_
  rw [I.local_load P hp, ← (I.row v).avg_const 1]
  exact (I.row v).avg_mono fun _ => atom_le _

end Reuse.Instance

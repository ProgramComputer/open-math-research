import CutClaim
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace CutGame
open Finset
open scoped Classical
variable {α : Type} {V : Finset α} {e : α → α → Prop} {p : α → Color}

def loss (V : Finset α) (e : α → α → Prop) (p : α → Color) (v : α) (c : Color) :=
  ∑ w ∈ V, if e v w ∧ p w = c then 1 else 0

/-- In a stable profile a plan strictly reducing conflicts at every
changed vertex cannot have changed any vertex. -/
def Stable (V : Finset α) (e : α → α → Prop) (p : α → Color) :=
  ∀ q : α → Color, (∀ v ∈ V, q v ≠ p v → loss V e q v (q v) < loss V e p v (p v)) →
    ∀ v ∈ V, q v = p v

theorem degree (p : α → Color) (v : α) :
    payoff V e p v + loss V e p v (p v) = ∑ w ∈ V, if e v w then 1 else 0 := by
  unfold payoff loss
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : e v w <;> by_cases z : p w = p v <;> simp [h,z]

theorem deviation (h : ¬Stable V e p) :
    ∃ (q : α → Color) (S : Finset α), improves V e p q S := by
  unfold Stable at h
  obtain ⟨q,hq'⟩ := not_forall.mp h
  obtain ⟨f,g'⟩ := not_imp.mp hq'
  obtain ⟨v,hv'⟩ := not_forall.mp g'
  obtain ⟨hv,hq⟩ := not_imp.mp hv'
  refine ⟨q,V.filter fun w => q w ≠ p w,⟨v,mem_filter.mpr ⟨hv,hq⟩⟩, filter_subset _ _, ?_,?_⟩
  · intro w hw hn
    exact of_not_not fun a => hn (mem_filter.mpr ⟨hw,a⟩)
  intro w hw
  obtain ⟨b,z⟩ := mem_filter.mp hw
  have d := (degree (V := V) (e := e) p w).trans (degree q w).symm
  have g := f w b z
  exact ⟨z,by omega⟩

theorem Stable.nash (h : Stable V e p) (he : ∀ v, ¬e v v) (v : α) (hv : v ∈ V) (c : Color) :
    loss V e p v (p v) ≤ loss V e p v c := by
  by_contra! bad
  let q := fun w => if w = v then c else p w
  have eq : q v = c := by simp [q]
  have z : loss V e q v c = loss V e p v c := by
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w = v
    · subst w
      simp [he]
    simp [q,hw]
  have a : q v = p v := by
    apply h q _ v hv
    intro w _ hn
    by_cases hw : w = v
    · subst w
      rwa [eq,z]
    exact (hn (by simp [q,hw])).elim
  exact bad.ne (by rw [← eq,a])

end CutGame
end

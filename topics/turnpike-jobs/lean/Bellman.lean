import Expectation
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Dedup

noncomputable section
namespace Turnpike
open Classical

variable {p : ℝ} {m n k t : ℕ} {D : Jobs} {a : Action} {V : Value}

lemma split_card (D : Jobs) (r : ℕ) (hr : r ≤ D.card) :
    ∃ A B : Jobs, A+B = D ∧ A.card = r := by
  induction D using Multiset.induction_on generalizing r with
  | empty => simp at hr; exact ⟨0,0,by simp,by simp [hr]⟩
  | @cons j D ih =>
    cases r with
    | zero => exact ⟨0,_,zero_add _,rfl⟩
    | succ r =>
      rw [Multiset.card_cons] at hr
      obtain ⟨A,B,e,h⟩ := ih r (by omega)
      exact ⟨j ::ₘ A,B,by rw [Multiset.cons_add,e],by rw [Multiset.card_cons,h]⟩

lemma exists_action (m n : ℕ) (D : Jobs) : ∃ a, Legal m n D a := by
  obtain ⟨A,B,e,h⟩ := split_card D (min m (n+D.card) - min m n) (by omega)
  exact ⟨⟨min m n,A,B⟩,min_le_right _ _,e,
    show min m n + A.card = min m (n+D.card) by omega⟩

def actions (m n : ℕ) (D : Jobs) : Finset Action :=
  let subsets := D.powerset.toFinset
  (((Finset.range (n+1)).product (subsets.product subsets)).image
    (fun x => Action.mk x.1 x.2.1 x.2.2)).filter (Legal m n D)

import RmRaw
import RmDynLaw

/-!
Finite additivity and freshness suffice to recover the finite capped table law
from raw duration data. No bound on the raw entries is assumed.
-/

noncomputable section
namespace Reuse.RawLaw
open scoped Classical
variable {V : Type} {n : ℕ} {I : Instance V n} (L : RawLaw I)

/-- Finite unions of pairwise disjoint events. -/
theorem disjoint_sum {S : Type} [Fintype S] (E : S → Raw V n → Prop)
    (h : ∀ ω i j, E i ω → E j ω → i = j) :
    L.pr (fun ω => ∃ i, E i ω) = ∑ i, L.pr (E i) := by
  have aux (s : Finset S) :
      L.pr (fun ω => ∃ i ∈ s, E i ω) = ∑ i ∈ s, L.pr (E i) := by
    induction s using Finset.induction_on with
    | empty => simp [L.empty]
    | @insert i s hi ih =>
      simp only [Finset.exists_mem_insert, Finset.sum_insert hi]
      rw [← ih]
      apply L.union
      rintro ω hω ⟨j, hj, hjω⟩
      exact hi ((h ω i j hω hjω).symm ▸ hj)
  simpa using aux Finset.univ

/-- Prescribing finitely many capped cells gives the product of their masses.
At each insertion the event for the old cells ignores the new raw cell. -/
private theorem cell_product (τ : Table V n) (s : Finset (V × Fin n)) :
    L.pr (fun ω => ∀ q ∈ s, cap ω q.1 q.2 = τ q.1 q.2) =
      ∏ q ∈ s, (I.p q.1).p (τ q.1 q.2) := by
  induction s using Finset.induction_on with
  | empty => simp [L.total]
  | @insert q s hq ih =>
    obtain ⟨v, t⟩ := q
    let E (ω : Raw V n) := ∀ q ∈ s, cap ω q.1 q.2 = τ q.1 q.2
    have he (ω η : Raw V n)
        (h : ∀ w i, w ≠ v ∨ i ≠ t → ω w i = η w i) : E ω ↔ E η := by
      have eq (q : V × Fin n) (hq' : q ∈ s) : cap ω q.1 q.2 = cap η q.1 q.2 := by
        have ne : q.1 ≠ v ∨ q.2 ≠ t := by
          by_cases hv : q.1 = v
          · right
            intro ht
            have heq : q = (v, t) := Prod.ext hv ht
            exact hq (heq ▸ hq')
          · exact Or.inl hv
        exact congrArg (clip n) (h _ _ ne)
      exact ⟨fun hω q hq' => (eq q hq').symm.trans (hω q hq'),
        fun hη q hq' => (eq q hq').trans (hη q hq')⟩
    simp only [Finset.forall_mem_insert, Finset.prod_insert hq]
    rw [mul_comm, ← ih, ← L.fresh v t E he]
    exact congrArg L.pr (funext fun _ => propext and_comm)

variable [Fintype V] [LinearOrder V]

/-- The law of the full capped table is the finite product law. -/
theorem cap_mass (τ : Table V n) : L.pr (fun ω => cap ω = τ) = I.table.p τ := by
  have he : (fun ω => cap ω = τ) =
      (fun ω => ∀ q ∈ (Finset.univ : Finset (V × Fin n)), cap ω q.1 q.2 = τ q.1 q.2) := by
    funext ω
    apply propext
    constructor
    · intro h q _
      rw [h]
    · intro h
      exact funext fun v => funext fun t => h (v, t) (Finset.mem_univ _)
  rw [he, L.cell_product, Fintype.prod_prod_type]
  rfl

/-- Every event determined by the capped table has the same probability under
the raw law and the finite model. -/
theorem cap_event (P : Table V n → Prop) :
    L.pr (fun ω => P (cap ω)) = I.table.avg (fun τ => atom (P τ)) := by
  let E (τ : Table V n) (ω : Raw V n) := cap ω = τ ∧ P τ
  have disj (ω : Raw V n) (σ τ : Table V n) (hσ : E σ ω) (hτ : E τ ω) : σ = τ :=
    hσ.1.symm.trans hτ.1
  have he : (fun ω => P (cap ω)) = (fun ω => ∃ τ, E τ ω) := by
    funext ω
    simp [E]
  rw [he, L.disjoint_sum E disj, Law.avg]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases h : P τ
  · simp [E, h, atom, L.cap_mass]
  · simp [E, h, atom, L.empty]

/-- Averaging the implemented policy over arbitrary raw durations gives the
finite capped-table expectation, for each fixed rank vector. -/
theorem project {R : Type} [Fintype R] (D : RankKit R) (r : V → R) :
    L.earned (I.run D r) = I.table.avg (I.payoff (I.greedy D r)) := by
  rw [I.expected_reward, earned]
  apply congrArg (reward I.c)
  funext v t
  exact L.cap_event (fun τ => I.greedy D r τ v t)

end Reuse.RawLaw

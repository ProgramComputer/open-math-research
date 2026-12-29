import Paths
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union

/-! At a fixed scale, look for the group with the greatest excess of jobs
over discounted capacity. The empty group realizes zero. -/
namespace Booking
open Finset

def slots (F : Offers) (a : State) (X : Finset ℕ) := X.biUnion (available F a)

def penalty (F : Offers) (a : State) (k : ℕ) (X : Finset ℕ) : ℕ :=
  (k+1)*X.card - k*(slots F a X).card

def phi (F : Offers) (a : State) (k : ℕ) : ℕ := a.jobs.powerset.sup (penalty F a k)

variable {F : Offers} {a b : State} {k i : ℕ} {X Y : Finset ℕ}

lemma pays (F : Offers) (k : ℕ) (hx : X ⊆ a.jobs) :
    (k+1)*X.card ≤ phi F a k + k*(slots F a X).card := by
  exact Nat.sub_le_iff_le_add.mp
    (show penalty F a k X ≤ phi F a k from le_sup (mem_powerset.mpr hx))

lemma attain (F : Offers) (a : State) (k : ℕ) :
    ∃ X ⊆ a.jobs, phi F a k + k*(slots F a X).card = (k+1)*X.card := by
  by_cases he : phi F a k = 0
  · exact ⟨∅,empty_subset _,by simp [slots,he]⟩
  obtain ⟨X,hx,hmax⟩ := exists_max_image a.jobs.powerset (penalty F a k) (powerset_nonempty _)
  have hm : phi F a k ≤ penalty F a k X := Finset.sup_le_iff.mpr hmax
  refine ⟨X,mem_powerset.mp hx,?_⟩
  have p := pays F k (mem_powerset.mp hx)
  unfold penalty at hm
  omega

lemma capacity (ha : Feasible F a) (k : ℕ) : phi F a k ≤ a.jobs.card := by
  obtain ⟨X,hx,e⟩ := attain F a k
  have hall : X.card ≤ (slots F a X).card := by
    apply card_le_card_of_injOn a.loc
    · intro j hj
      exact mem_biUnion.mpr ⟨j,hj,own ha (hx hj)⟩
    · exact fun _ hu _ hv h => ha.1 (hx hu) (hx hv) h
  rw [Nat.succ_mul] at e
  have := Nat.mul_le_mul_left k hall
  have := card_le_card hx
  omega

lemma expand (hx : X ⊆ a.jobs)
    (e : phi F a k + k*(slots F a X).card = (k+1)*X.card)
    (hy : Y ⊆ a.jobs) (dis : Disjoint Y X) :
    (k+1)*Y.card ≤ k*(slots F a Y \ slots F a X).card := by
  have h := pays F k (union_subset hy hx)
  have sum := card_sdiff_add_card (slots F a Y) (slots F a X)
  have u : slots F a (Y ∪ X) = slots F a Y ∪ slots F a X := union_biUnion
  rw [card_union_of_disjoint dis,u,← sum,Nat.mul_add,Nat.mul_add] at h
  omega

def Shrinks (F : Offers) (a b : State) :=
  a.jobs ⊆ b.jobs ∧ ∀ j ∈ a.jobs, available F b j ⊆ available F a j

lemma fewer (h : Shrinks F a b) (hx : X ⊆ a.jobs) : slots F b X ⊆ slots F a X := by
  intro s hs
  obtain ⟨j,hj,hjs⟩ := mem_biUnion.mp hs
  exact mem_biUnion.mpr ⟨j,hj,h.2 j (hx hj) hjs⟩

lemma monotone (h : Shrinks F a b) (k : ℕ) : phi F a k ≤ phi F b k := by
  obtain ⟨X,hx,e⟩ := attain F a k
  have sub : X ⊆ b.jobs := fun _ hu => h.1 (hx hu)
  have p := pays F k sub
  have := Nat.mul_le_mul_left k (card_le_card (fewer h hx))
  omega

lemma charge (h : Shrinks F a b) (hi : i ∉ a.jobs) (hi' : i ∈ b.jobs)
    (hx : X ⊆ a.jobs) (e : phi F a k + k*(slots F a X).card = (k+1)*X.card)
    (confined : available F b i ⊆ slots F a X) :
    phi F a k + (k+1) ≤ phi F b k := by
  have incl : slots F b (insert i X) ⊆ slots F a X := by
    intro s hs
    obtain ⟨j,hj,hsj⟩ := mem_biUnion.mp hs
    rcases mem_insert.mp hj with eq|mem
    · subst j
      exact confined hsj
    · exact fewer h hx (mem_biUnion.mpr ⟨j,mem,hsj⟩)
  have sub : insert i X ⊆ b.jobs :=
    insert_subset hi' (fun _ hu => h.1 (hx hu))
  have p := pays F k sub
  rw [card_insert_of_notMem (fun m => hi (hx m)),Nat.mul_succ] at p
  have := Nat.mul_le_mul_left k (card_le_card incl)
  omega
end Booking

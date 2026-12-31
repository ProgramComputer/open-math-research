import AdmissionClaim
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max

noncomputable section
open scoped Classical
open Finset
namespace AdmissionClaim
variable {m : ℕ}

def Stream (xs : List Job) : Prop :=
  Legal xs ∧ xs.Pairwise (fun i j => i.r < j.r)

/-- All releases are strictly before the indicated bound. -/
def Early (xs : List Job) (b : ℝ) : Prop := ∀ i ∈ xs, i.r < b

lemma Early.weaken {xs : List Job} {b d : ℝ} (h : Early xs b) (l : b ≤ d) :
    Early xs d := fun i hi => (h i hi).trans_le l

lemma later {xs : List Job} {a b : ℝ} (h : Early xs b) (l : a < b) :
    ∃ r, Early xs r ∧ a < r ∧ r < b := by
  induction xs generalizing a with
  | nil => exact ⟨(a+b)/2, by simp [Early], by linarith, by linarith⟩
  | cons j xs ih =>
    obtain ⟨r, hr, u, v⟩ := ih (fun i hi => h i (by simp [hi]))
      (max_lt l (h j (by simp)))
    obtain ⟨x,y⟩ := max_lt_iff.mp u
    refine ⟨r, ?_, x, v⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact y
    · exact hr i hi

lemma grow {xs : List Job} (s : Stream xs) {j : Job} (hr : Early xs j.r)
    (h : 0 ≤ j.r ∧ 0 < j.p ∧ j.r + 2*j.p ≤ j.d) : Stream (xs ++ [j]) := by
  refine ⟨⟨?_, List.pairwise_append.mpr ⟨s.1.2, by simp, ?_⟩⟩,
    List.pairwise_append.mpr ⟨s.2, by simp, ?_⟩⟩
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact s.1.1 i hi
    · rw [List.mem_singleton.mp hi]
      exact h
  · intro i hi k hk
    rw [List.mem_singleton.mp hk]
    exact (hr i hi).le
  · intro i hi k hk
    rw [List.mem_singleton.mp hk]
    exact hr i hi

lemma next_decision (A : Algorithm m) {xs : List Job} {j : Job}
    (h : Stream xs) (h' : Stream (xs ++ [j])) :
    ∃ z, A.run (xs ++ [j]) = A.run xs ++ [(j,z)] ∧ Fits (m:=m) (j,z) := by
  obtain ⟨ys, hy⟩ := A.committed xs [j] h'.1
  obtain ⟨e, f, _⟩ := A.feasible _ h'.1
  rw [hy, List.map_append, (A.feasible _ h.1).1] at e
  have em := List.append_cancel_left e
  obtain ⟨v, rfl, hv⟩ := List.map_eq_singleton_iff.mp em
  rcases v with ⟨v,z⟩
  change v = j at hv
  subst v
  exact ⟨z, hy, f _ (by rw [hy]; simp)⟩

lemma append_load (s t : Schedule m) : load (s ++ t) = load s + load t := by
  simp [load]

lemma join {xs ys : List Job} {s t : Schedule m}
    (a : Feasible xs s) (b : Feasible ys t)
    (h : ∀ e ∈ s, ∀ f ∈ t, Compatible e f) :
    Feasible (xs ++ ys) (s ++ t) := by
  refine ⟨by rw [List.map_append,a.1,b.1], ?_, List.pairwise_append.mpr ⟨a.2.2,b.2.2,h⟩⟩
  intro e he
  exact (List.mem_append.mp he).elim (a.2.1 e) (b.2.1 e)

end AdmissionClaim

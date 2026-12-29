import TargetClaim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

namespace TargetDate

variable {s : State} {d t k : ℕ} {v x : ℝ} {xs : List ℝ}

theorem single (h : xs.sum ≤ 1) : Feasible xs 1 :=
  ⟨[xs],rfl, by simp, by simp [h]⟩

theorem min_single (h : xs.sum ≤ 1) (ne : xs ≠ []) : Optimal xs 1 := by
  refine ⟨single h,?_⟩
  rintro m ⟨bins,rfl,p,_⟩
  cases bins with
  | nil => simp at p; exact (ne p).elim
  | cons => simp

theorem one_total (h : Feasible xs 1) : xs.sum ≤ 1 := by
  rcases h with ⟨bins,len,p,h⟩
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
  rw [← p.sum_eq]
  simpa using h b (by simp)

theorem no_room (h : (s d).sum ≤ 1) (big : 1 < x + (s d).sum) :
    ¬ Fits s x d := by
  rintro ⟨ne,k,opt,more⟩
  have a := opt.2 _ (single h)
  have b := (min_single h ne).2 k opt.1
  have hk : k = 1 := le_antisymm a b
  rw [hk] at more
  have low := one_total more
  rw [List.sum_cons] at low
  exact (not_le.mpr big) low

theorem room (ne : s d ≠ []) (h : (s d).sum ≤ 1) (k : x+(s d).sum ≤ 1) :
    Fits s x d :=
  ⟨ne,1,min_single h ne,single (by rw [List.sum_cons];exact k)⟩

@[simp] theorem atPut (s : State) (d : ℕ) (x : ℝ) : put s d x d = x :: s d := by
  simp [put]
theorem away (s : State) (x : ℝ) (e : t ≠ d) : put s d x t = s t := by
  simp [put,e]

def Sparse (s : State) (n : ℕ) : Prop :=
  ∃ T : Finset ℕ, T.card = n ∧ (∀ d, d ∈ T ↔ s d ≠ []) ∧ ∀ d, (s d).sum ≤ 1

theorem Sparse.cost (h : Sparse s k) : Cost s k := by
  obtain ⟨T,rfl,hh,g⟩ := h
  exact ⟨T,fun _ => 1,hh,fun d hd => min_single (g d) ((hh d).mp hd),by simp⟩

theorem init : Sparse (fun _ => []) 0 := ⟨∅,rfl,by simp,by simp⟩

theorem Sparse.new (h : Sparse s k) (e : s d = []) (hx : x ≤ 1) :
    Sparse (put s d x) (k+1) := by
  obtain ⟨T,rfl,hh,g⟩ := h
  have hn : d ∉ T := fun hd => (hh d).mp hd e
  refine ⟨insert d T,Finset.card_insert_of_notMem hn,?_,?_⟩
  · intro v
    by_cases p : v = d
    · subst v; simp
    simp [p,away _ _ p,hh]
  intro v
  by_cases p : v = d
  · subst v;simpa [e] using hx
  rw [away _ _ p]
  exact g _

theorem Sparse.used (h : Sparse s k) (e : s d ≠ []) (hx : x + (s d).sum ≤ 1) :
    Sparse (put s d x) k := by
  obtain ⟨T,rfl,hh,g⟩ := h
  refine ⟨T,rfl,?_,?_⟩
  · intro v
    by_cases p : v = d
    · subst v; simp [hh,e]
    rw [away _ _ p,hh]
  intro v
  by_cases p : v = d
  · subst v;simpa using hx
  rw [away _ _ p]
  exact g _

end TargetDate

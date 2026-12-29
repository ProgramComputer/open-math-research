import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Function

namespace TwoFacility.Vote

abbrev Site := Fin 4

def Rich {X : Type} (d : X → Site → ℝ) : Prop :=
  ∀ a b c : Site, a ≠ b → b ≠ c → a ≠ c →
    ∃ u : X, d u a < d u b ∧ d u b < d u c ∧
      ∀ k : Site, k ≠ a → k ≠ b → k ≠ c → d u c < d u k

variable {I X : Type} [Fintype I] (d : X → Site → ℝ) (f : (I → X) → Site)
  (sp : ∀ (x y : I → X) (i : I), (∀ j, j ≠ i → x j = y j) → d (x i) (f x) ≤ d (x i) (f y))
  (strict : ∀ u i j, d u i = d u j → i = j)

/- A winner stays selected when no voter lowers it below a former inferior.
We change reports one at a time to use the two directions of strategyproofness. -/
include sp strict in
lemma preserve (x y : I → X)
    (h : ∀ i k, k ∈ Set.range f → d (x i) (f x) < d (x i) k →
      d (y i) (f x) < d (y i) k) : f y = f x := by
  classical
  let p (s : Finset I) (i : I) := if i ∈ s then y i else x i
  have hp (s : Finset I) : f (p s) = f x := by
    induction s using Finset.induction_on with
    | empty =>
      have he : p ∅ = x := by funext i; simp [p]
      rw [he]
    | @insert i s hi ih =>
      have he (j : I) (hj : j ≠ i) : p s j = p (insert i s) j := by simp [p, hj]
      have ho : p s i = x i := by simp [p, hi]
      have hn : p (insert i s) i = y i := by simp [p]
      have h₁ := sp (p s) (p (insert i s)) i he
      have h₂ := sp (p (insert i s)) (p s) i (fun j hj => (he j hj).symm)
      rw [ho, ih] at h₁
      rw [hn, ih] at h₂
      rcases h₁.eq_or_lt with e|e
      · exact (strict _ _ _ e).symm
      · exact False.elim ((not_lt_of_ge h₂) (h i _ ⟨_, rfl⟩ e))
  have he : p Finset.univ = y := by funext i; simp [p]
  simpa only [he] using hp Finset.univ

include sp strict in
theorem unanimity (a : Site) (ha : a ∈ Set.range f) (x : I → X)
    (hx : ∀ i k, k ∈ Set.range f → k ≠ a → d (x i) a < d (x i) k) :
    f x = a := by
  obtain ⟨y,rfl⟩ := ha
  apply preserve d f sp strict y x
  intro i k hk h
  exact hx i k hk (fun e => (ne_of_lt h) (congrArg (d (y i)) e.symm))

def FirstTwo (u : X) (a b : Site) : Prop :=
  d u a < d u b ∧ ∀ k, k ≠ a → k ≠ b → d u b < d u k

lemma first_two (rich : Rich d) {a b : Site} (hab : a ≠ b) :
    ∃ u, FirstTwo d u a b := by
  have hs : ∀ x y : Fin 4, ∃ z : Fin 4, x ≠ z ∧ y ≠ z := by decide
  have hc := hs a b
  obtain ⟨c,hac,hbc⟩ := hc
  obtain ⟨u,h₁,h₂,h₃⟩ := rich a b c hab hbc hac
  refine ⟨u, h₁, ?_⟩
  intro k hka hkb
  by_cases hkc : k = c
  · rw [hkc]; exact h₂
  · exact h₂.trans (h₃ k hka hkb hkc)

lemma FirstTwo.top {d : X → Site → ℝ} {u : X} {a b : Site}
    (h : FirstTwo d u a b) (k : Site) (hk : k ≠ a) : d u a < d u k := by
  by_cases e : k = b
  · rw [e]; exact h.1
  · exact h.1.trans (h.2 k hk e)

include sp strict in
lemma dominated (rich : Rich d) {a : Site} (ha : a ∈ Set.range f)
    (x : I → X) (e : a ≠ f x) (h : ∀ i, d (x i) a < d (x i) (f x)) : False := by
  obtain ⟨u,hu⟩ := first_two d rich e
  have hy := unanimity d f sp strict a ha (fun _ => u) (fun _ k _ hk => hu.top k hk)
  have hx := preserve d f sp strict x (fun _ => u) (by
    intro i k _ hk
    exact hu.2 k (fun ek => (ne_of_lt ((h i).trans hk)) (congrArg (d (x i)) ek.symm))
      (fun ek => (ne_of_lt hk) (congrArg (d (x i)) ek.symm)))
  exact e (hy.symm.trans hx)

end TwoFacility.Vote

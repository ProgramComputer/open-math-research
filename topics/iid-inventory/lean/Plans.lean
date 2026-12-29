import Attain

namespace Inventory
open Plan
noncomputable section

/-- Remove the setup jump temporarily. A charge of five will be
added to the minimum and compared with doing nothing. -/
def smoothCost {n : ℕ} (x q : ℝ) (a b : Plan n) : ℝ :=
  q + (24*(penalty (x+q-2) + cost (x+q-2) a) +
    penalty (x+q-9) + cost (x+q-9) b) / 25

theorem splitCost {n : ℕ} (x q : ℝ) (a b : Plan n) :
    cost x (order q a b) = smoothCost x q a b + (if q = 0 then 0 else 5) := by
  rw [cost,purchase,smoothCost]
  ring

theorem changeOrder {n : ℕ} (x : ℝ) (a b : Plan n)
    {q r t : ℝ} (h : q ≤ r+t) (g : r ≤ q+t) :
    smoothCost x q a b ≤ smoothCost x r a b + (18+(n:ℝ)*17)*t := by
  have h₁ : ∀ d : ℝ, x+q-d ≤ x+r-d+t := by intro d; linarith
  have g₁ : ∀ d : ℝ, x+r-d ≤ x+q-d+t := by intro d; linarith
  unfold smoothCost
  linarith only [h,penalty_le (h₁ 2) (g₁ 2),penalty_le (h₁ 9) (g₁ 9),
    lip a (h₁ 2) (g₁ 2),lip b (h₁ 9) (g₁ 9)]

theorem optimum (n : ℕ) (x : ℝ) :
    ∃ p : Plan n, legal p ∧ ∀ r : Plan n, legal r → cost x p ≤ cost x r := by
  induction n generalizing x with
  | zero =>
    refine ⟨done, trivial, ?_⟩
    intro r _
    cases r
    exact le_rfl
  | succ n ih =>
    let a (x : ℝ) := Classical.choose (ih x)
    have best (x : ℝ) : legal (a x) ∧ ∀ r : Plan n, legal r → cost x (a x) ≤ cost x r :=
      Classical.choose_spec (ih x)
    let U (q : ℝ) := a (x+q-2)
    let R (q : ℝ) := a (x+q-9)
    let f (q : ℝ) := smoothCost x q (U q) (R q)
    have low (q : ℝ) (b c : Plan n) (hb : legal b) (hc : legal c) :
        f q ≤ smoothCost x q b c := by
      unfold f smoothCost U R
      linarith only [(best (x+q-2)).2 b hb,(best (x+q-9)).2 c hc]
    have high (q r t : ℝ) (h : q ≤ r+t) (g : r ≤ q+t) :
        f q ≤ f r + (18+(n:ℝ)*17)*t :=
      (low q (U r) (R r) (best _).1 (best _).1).trans (changeOrder x _ _ h g)
    have h : 0 < (18+(n:ℝ)*17) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨q,h₀,h₁,hq⟩ := least f _ h high
    let p (r : ℝ) := order r (U r) (R r)
    have good (r : ℝ) (u : 0 ≤ r) (v : r ≤ 3) : legal (p r) :=
      ⟨u,v,(best _).1,(best _).1⟩
    have val (r : ℝ) : cost x (p r) = f r + (if r = 0 then 0 else 5) :=
      splitCost x r (U r) (R r)
    have win : ∀ v : Plan (n+1), legal v →
        min (cost x (p 0)) (cost x (p q)) ≤ cost x v := by
      intro v hv
      cases v with
      | order r b c =>
        obtain ⟨r₀,r₁,hb,hc⟩ := hv
        rw [val,val,splitCost]
        have z := low r b c hb hc
        by_cases e : r = 0
        · subst r
          exact (min_le_left _ _).trans (add_le_add_left z _)
        · apply (min_le_right _ _).trans
          refine add_le_add ((hq r r₀ r₁).trans z) ?_
          simp only [e,↓reduceIte]
          split <;> norm_num
    rcases le_total (cost x (p 0)) (cost x (p q)) with e | e
    · rw [min_eq_left e] at win
      exact ⟨p 0,good _ le_rfl (by norm_num),win⟩
    · rw [min_eq_right e] at win
      exact ⟨p q,good _ h₀ h₁,win⟩

end
end Inventory

import YardClaim
import Mathlib.Tactic.Linarith

noncomputable section
namespace Yard
open Job

theorem speed {x : ℝ} {a : Leg} (ok : legal x a) :
    x-a.dest ≤ a.time ∧ a.dest-x ≤ a.time := by
  obtain ⟨_,_,t,h⟩ := ok
  cases e : a.work with
  | none =>
    simp only [e] at h
    rcases h with h|h|h <;> constructor <;> linarith
  | some j =>
    cases j <;> simp only [e,interval] at h <;>
      rcases h with ⟨f,⟨g,k⟩|⟨g,k⟩⟩ <;> constructor <;> linarith

theorem home {x T : ℝ} {A : Route} (h : trip x 0 T A) : x ≤ T := by
  induction A generalizing x T with
  | nil => obtain ⟨rfl,rfl⟩ := h; exact le_rfl
  | cons a A ih =>
    obtain ⟨f,g⟩ := h
    linarith only [(speed f).1, ih g]

theorem long_job {x T : ℝ} {A : Route} (h : trip x 0 T A)
    (j : Job) (hj : j = first ∨ j = opposite) (serve : j ∈ jobs A) : 567 ≤ x+T := by
  induction A generalizing x T with
  | nil => simp [jobs] at serve
  | cons a A ih =>
    obtain ⟨f,g⟩ := h
    have r : a.work = some j ∨ j ∈ jobs A := by
      rcases List.mem_filterMap.mp serve with ⟨b,hb,e⟩
      rcases List.mem_cons.mp hb with rfl|hb
      · exact Or.inl e
      · exact Or.inr (List.mem_filterMap.mpr ⟨b,hb,e⟩)
    rcases r with e|e
    · have d := home g
      have k := f.2.2.2
      rcases hj with rfl | rfl <;> simp only [e,interval] at k <;>
        rcases k with ⟨u,⟨v,w⟩|⟨v,w⟩⟩ <;> linarith
    · linarith only [ih g e,(speed f).2]

theorem prefix_cost {A B : Route} {T : ℝ} (ok : schedule T A B)
    (i j : ℕ) (c : cuts A i j) (h : (0 < i ∧ 0 < j) ∨ jobs A ≠ [] ∨ 0 < i+j) :
    567 ≤ T ∧ 4 * (419:ℝ) < 3 * T := by
  have e : 0 < i ∨ 0 < j := by
    by_contra! g
    obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 0 := by omega
    have z : jobs A = [] := by
      have k := c.2.2
      cases b : jobs A with
      | nil => rfl
      | cons a l => specialize k a; simp [b] at k
    simp [z] at h
  have b : 567 ≤ 0+T := by
    rcases e with e|e
    · apply long_job ok.1 first (Or.inl rfl)
      apply (c.2.2 _).mpr
      left
      cases i with
      | zero => omega
      | succ i => simp [padA]
    · apply long_job ok.1 opposite (Or.inr rfl)
      apply (c.2.2 _).mpr
      right
      cases j with
      | zero => omega
      | succ j => simp [padB]
  constructor <;> linarith
end Yard
end

import Basic

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

def flag (z t : ℝ) : ℝ := if t ≤ z then 1 else 0

/-- A finite average written as a linear functional. The strict inequality
ensures that some actual outcome does at least as well as the average. -/
structure Draw (b : ℝ) where
  E : (ℝ → ℝ) → ℝ
  add : ∀ f g, E (fun r => f r + g r) = E f + E g
  scale : ∀ (w : ℝ) f, E (fun r => w * f r) = w * E f
  const : ∀ z : ℝ, E (fun _ => z) = b*z
  congr : ∀ {f g}, (∀ r, 0 < r → r ≤ b → f r = g r) → E f = E g
  pos : ∀ f, (∀ r, 0 < r → r ≤ b → 0 < f r) → 0 < b → 0 < E f

def step (u b : ℝ) (hu : 0 ≤ u) (h : u ≤ b) (d : Draw u) : Draw b where
  E f := d.E f + (b-u)*f b
  add f g := by rw [d.add]; ring
  scale w f := by rw [d.scale]; ring
  const z := by rw [d.const]; ring
  congr := by
    intro f g e
    rw [d.congr (f := f) (g := g) (fun r hr hr' => e r hr (hr'.trans h))]
    rcases hu.trans h |>.eq_or_lt with he|he
    · have a : b = u := by linarith
      simp [a]
    rw [e b he le_rfl]
  pos := by
    intro f hf hb
    have hf' := hf b hb le_rfl
    rcases hu.eq_or_lt with a|a
    · have eq : d.E f = 0 := by
        rw [d.congr (g := fun _ => 0) (fun r r₁ r₂ => by exfalso; linarith), d.const, mul_zero]
      rw [eq,zero_add]
      exact mul_pos (by linarith) hf'
    exact add_pos_of_pos_of_nonneg (d.pos f (fun r e g => hf r e (g.trans h)) a)
      (mul_nonneg (sub_nonneg.mpr h) hf'.le)

def zeroDraw : Draw 0 where
  E _ := 0
  add _ _ := by ring
  scale _ _ := by ring
  const _ := by ring
  congr _ := rfl
  pos _ _ h := (lt_irrefl _ h).elim

theorem cuts (s : Finset ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hs : ∀ z ∈ s, 0 ≤ z ∧ z ≤ b) : ∃ d : Draw b, ∀ z ∈ s, d.E (flag z) = z := by
  revert b
  refine Finset.strongInductionOn s ?_
  intro s ih b hb hs
  rcases s.eq_empty_or_nonempty with rfl|hn
  · exact ⟨step 0 b le_rfl hb zeroDraw,by simp⟩
  let u := s.max' hn
  have hm : u ∈ s := max'_mem _ _
  have hu : ∀ z ∈ s, z ≤ u := fun z hz => le_max' _ _ hz
  obtain ⟨lo,hi⟩ := hs u hm
  obtain ⟨d,h⟩ := ih _ (erase_ssubset hm) u lo fun z hz =>
    ⟨(hs _ (mem_of_mem_erase hz)).1,hu _ (mem_of_mem_erase hz)⟩
  refine ⟨step u b lo hi d,fun z hz => ?_⟩
  have f : d.E (flag z) = z := by
    by_cases a : z = u
    · subst z
      rw [d.congr (g := fun _ => 1) (fun r _ e => by simp [flag,e]),d.const,mul_one]
    exact h _ (mem_erase.mpr ⟨a,hz⟩)
  change d.E (flag z) + (b-u)*flag z b = z
  rw [f]
  rcases hi.eq_or_lt with e|e
  · simp [e]
  simp [flag,not_le.mpr ((hu z hz).trans_lt e)]

namespace Draw
variable (d : Draw 1)

theorem fixed (z : ℝ) : d.E (fun _ => z) = z := by rw [d.const,one_mul]

theorem sub (f g : ℝ → ℝ) : d.E (fun r => f r - g r) = d.E f - d.E g := by
  have a := d.add (fun r => f r - g r) g
  simp only [sub_add_cancel] at a
  linarith

theorem mul (f : ℝ → ℝ) (a : ℝ) : d.E (fun r => f r * a) = d.E f * a := by
  simp only [mul_comm _ a,d.scale]

theorem over {α : Type} (s : Finset α) (f : ℝ → α → ℝ) :
    d.E (fun r => ∑ i ∈ s, f r i) = ∑ i ∈ s, d.E (fun r => f r i) := by
  induction s using Finset.induction_on with
  | empty => simp [d.fixed]
  | @insert a t ha ih => simp only [sum_insert ha,d.add,ih]

theorem mean (s : Finset ℕ) (f : ℝ → ℕ → ℕ → ℝ) :
    d.E (fun r => mass s (f r)) = mass s (fun i j => d.E (fun r => f r i j)) := by
  simp only [mass,div_eq_mul_inv,d.mul,d.add,d.over]

theorem select (f : ℝ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ f r ≤ d.E f := by
  by_contra h
  have g := d.pos (fun r => f r - d.E f) (fun r h₁ h₂ =>
    sub_pos.mpr (lt_of_not_ge fun e => h ⟨r,h₁,h₂,e⟩)) zero_lt_one
  rw [d.sub,d.fixed,sub_self] at g
  exact (lt_irrefl _ g)

end Draw

end PairSearch
end

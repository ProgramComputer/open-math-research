import RCuts

/-! The tests use only nonnegative prices, so additional purchases help.
All of their costs are linear in the net demand path. -/
noncomputable section
namespace Recharge.Test

variable {p : Box} {z : Test}

lemma induction (P : Test → Prop) (hs : P (start p))
    (hi : ∀ i, i < p.n → P (single p i))
    (hg : ∀ i, i < p.n → ∀ a, P a → ∀ b ∈ grow p i a, P b)
    (hz : z ∈ checks p p.n) : P z := by
  have lay : ∀ t, t ≤ p.n → ∀ a ∈ layer p t, P a := by
    intro t
    induction t with
    | zero => simp [layer,hs]
    | succ t ih =>
      intro ht a ha
      rw [layer,List.mem_cons] at ha
      rcases ha with rfl|ha
      · exact hs
      · obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
        exact hg t ht b (ih (Nat.le_of_succ_le ht) _ hb) _ h
  suffices ∀ t, t ≤ p.n → z ∈ checks p t → P z from this _ le_rfl hz
  intro t
  induction t with
  | zero => simp [checks]
  | succ t ih =>
    intro ht h
    rw [checks,List.mem_cons,List.mem_append] at h
    rcases h with h|h|h
    · exact h.symm ▸ hi _ ht
    · exact lay _ ht z h
    · exact ih (Nat.le_of_succ_le ht) h

structure Good (p : Box) (z : Test) : Prop where
  budget_nn : 0 ≤ z.budget
  mono : ∀ (x y : Path), (∀ i, i < p.n → x i ≤ y i) → z.cost x ≤ z.cost y
  linear : ∀ (x y : Path) (a b : ℝ),
    z.cost (fun j => a*x j+b*y j) = a*z.cost x+b*z.cost y

lemma good (hz : z ∈ checks p p.n) : Good p z := by
  apply induction (Good p) _ _ _ hz
  · exact ⟨p.capacity,fun _ _ _ => le_rfl, fun _ _ _ _ => by simp [start]⟩
  · exact fun i hi => ⟨(p.rates i hi).2, fun _ _ h => h i hi, fun _ _ _ _ => rfl⟩
  · intro i hi a ha b hb
    simp only [grow,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · refine ⟨ha.budget_nn,fun x y h => add_le_add (ha.mono x y h) (h i hi),?_⟩
      intro x y c d
      dsimp
      rw [ha.linear]
      ring
    · refine ⟨ha.budget_nn,fun x y h => add_le_add (ha.mono x y h)
        (mul_le_mul_of_nonneg_left (h i hi) (p.eff i hi).1.le),?_⟩
      intro x y c d
      dsimp
      rw [ha.linear]
      ring
    · exact ⟨add_nonneg ha.budget_nn (p.rates i hi).1,ha.mono,ha.linear⟩

lemma Good.scale (h : Good p z) (x : Path) (a : ℝ) :
    z.cost (fun i => a*x i) = a * z.cost x := by
  simpa using h.linear x x a 0

lemma Good.sub (h : Good p z) (x y : Path) :
    z.cost (fun i => x i - y i) = z.cost x - z.cost y := by
  simpa [sub_eq_add_neg] using h.linear x y 1 (-1)

def weight (z : Test) := z.cost (fun _ => 1)

lemma Good.const (h : Good p z) (v : ℝ) :
    z.cost (fun _ => v) = v * z.weight := by simpa [weight] using h.scale (fun _ => 1) v

lemma Good.nn (h : Good p z) {x : Path} (hx : ∀ i, i < p.n → 0 ≤ x i) : 0 ≤ z.cost x := by
  simpa only [h.const 0,zero_mul] using h.mono (fun _ => 0) x hx

lemma Good.zero (h : Good p z) (hw : z.weight = 0) (x : Path) : z.cost x ≤ 0 := by
  have a := h.mono x (fun _ => peak x p.n) (fun _ hi => peak_at x hi)
  rwa [h.const,hw,mul_zero] at a

end Recharge.Test

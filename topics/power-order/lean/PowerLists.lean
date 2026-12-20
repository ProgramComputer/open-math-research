import PowerQuestion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace PowerOrder

def span (B : List Job) : ℝ := (B.map Job.time).sum

@[simp] lemma span_nil : span [] = 0 := by simp [span]

@[simp] lemma span_cons (k : Job) (B : List Job) :
    span (k :: B) = k.time + span B := by simp [span]

@[simp] lemma span_append (A B : List Job) : span (A ++ B) = span A + span B := by
  simp [span]

lemma span_nonneg (B : List Job) : 0 ≤ span B := by
  induction B with
  | nil => simp
  | cons k B ih => rw [span_cons]; exact add_nonneg k.pos.le ih

lemma cost_join (p t : ℝ) (A B : List Job) :
    cost p t (A ++ B) = cost p t A + cost p (t+span A) B := by
  induction A generalizing t with
  | nil => simp [cost]
  | cons k A ih =>
    simp only [List.cons_append, cost, span_cons, ih, add_assoc]

/-- It suffices to improve the section starting at the displaced job. -/
def Improve (p t : ℝ) (i j : Job) (B : List Job) : Prop :=
  ∃ S : List Job, S.Perm (j :: (B ++ [i])) ∧ cost p t S < cost p t (j :: (B ++ [i]))

lemma lift_blocks (p : ℝ) (i j : Job)
    (h : ∀ (t : ℝ), 0 ≤ t → ∀ B, Improve p t i j B) : Global p i j := by
  intro A B C
  obtain ⟨S, hs, hl⟩ := h (0+span A) (by simpa using span_nonneg A) B
  have ht : span S = span (j :: (B ++ [i])) := (hs.map Job.time).sum_eq
  refine ⟨A ++ (S ++ C), ?_, ?_⟩
  · simpa using (hs.append_right C).append_left A
  · have hd : cost p 0 (A ++ (S ++ C)) < cost p 0 (A ++ ((j :: (B ++ [i])) ++ C)) := by
      rw [cost_join, cost_join p 0 A, cost_join p _ S, cost_join p _ (j :: _), ht]
      exact add_lt_add_right (add_lt_add_left hl _) _
    simpa using hd

lemma perm_back (i j : Job) (B : List Job) :
    (B ++ [i,j]).Perm (j :: (B ++ [i])) :=
  ((List.Perm.swap j i []).append_left B).trans List.perm_middle

lemma perm_front (i j : Job) (B : List Job) :
    (i :: j :: B).Perm (j :: (B ++ [i])) :=
  (List.Perm.swap j i B).trans (.cons _ (by
    simpa using (List.perm_middle (l₁ := B) (a := i) (l₂ := [])).symm))

lemma perm_swap (i j : Job) (B : List Job) :
    (i :: (B ++ [j])).Perm (j :: (B ++ [i])) :=
  (List.Perm.cons i (show (B ++ [j]).Perm (j :: B) by simp)).trans (perm_front i j B)

lemma adjacent (p : ℝ) (i j : Job) (hl : Local p i j) (t : ℝ) (ht : 0 ≤ t) :
    j.weight * ((t+i.time+j.time)^p - (t+j.time)^p) <
      i.weight * ((t+i.time+j.time)^p - (t+i.time)^p) := by
  have e := hl t ht
  simp only [cost, show t+j.time+i.time = t+i.time+j.time by ring] at e
  linarith

lemma old_cost (p t : ℝ) (i j : Job) (B : List Job) :
    cost p t (j :: (B ++ [i])) = j.weight * (t+j.time)^p +
      cost p (t+j.time) B + i.weight * (t+span B+i.time+j.time)^p := by
  rw [cost, cost_join, cost, cost, show t+j.time+span B+i.time = t+span B+i.time+j.time by ring]
  ring

lemma swap_cost (p t : ℝ) (i j : Job) (B : List Job) :
    cost p t (i :: (B ++ [j])) = i.weight * (t+i.time)^p +
      cost p (t+i.time) B + j.weight * (t+span B+i.time+j.time)^p := by
  rw [cost, cost_join, cost, cost, show t+i.time+span B+j.time = t+span B+i.time+j.time by ring]
  ring

end PowerOrder

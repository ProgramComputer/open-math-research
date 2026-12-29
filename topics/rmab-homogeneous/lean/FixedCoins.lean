import FixedModel

/-!
Each successor uses independent fair bits. The number entering each
of the two groups is deterministic once the action is fixed. We need
two further statistics, the expected number at A and the probability
that nobody arrives there.
-/
noncomputable section
namespace FixedArm
open State

inductive Outcome : Config → Action → Config → Prop where
  | nil : Outcome [] [] []
  | cons {s a y} (x : State) (u z : Bool) : Outcome s a y →
      Outcome (x :: s) (u :: a) (next x u z :: y)

def live1 : State → ℝ
  | A | B => 1
  | _ => 0
def safe1 : State → ℝ
  | W | G | H => 1
  | _ => 0
def a1 : State → ℝ
  | A => 1
  | _ => 0

def number (f : State → ℝ) : Config → ℝ
  | [] => 0
  | x :: xs => f x + number f xs
abbrev live := number live1
abbrev safe := number safe1
abbrev atA := number a1

def noA : Config → ℝ
  | [] => 1
  | x :: xs => (1-a1 x) * noA xs

def after (f : State → ℝ) : Config → Action → ℝ
  | x :: xs, u :: us => f (next x u false) + after f xs us
  | _, _ => 0

variable {s y : Config} {a : Action}

lemma Outcome.length (h : Outcome s a y) : y.length = s.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

lemma Outcome.counts (h : Outcome s a y) :
    live y = after live1 s a ∧ safe y = after safe1 s a := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons x u z _ ih =>
    have e : live1 (next x u z) = live1 (next x u false) ∧
        safe1 (next x u z) = safe1 (next x u false) := by
      cases x <;> cases u <;> cases z <;> simp [next,live1,safe1]
    simp only [live,safe,number,after,e.1,e.2] at *
    exact ⟨by rw [ih.1], by rw [ih.2]⟩

lemma possible (len : s.length = a.length) : ∃ y, Outcome s a y := by
  induction s generalizing a with
  | nil => cases a with
    | nil => exact ⟨[], .nil⟩
    | cons => simp at len
  | cons x xs ih =>
    cases a with
    | nil => simp at len
    | cons u us =>
      obtain ⟨y,h⟩ := ih (Nat.succ.inj len)
      exact ⟨_, .cons x u false h⟩

lemma jmono {f g : Config → ℝ} (h : ∀ z, Outcome s a z → f z ≤ g z)
    (len : s.length = a.length) : joint s a f ≤ joint s a g := by
  induction s generalizing a f g with
  | nil => cases a with
    | nil => exact h [] .nil
    | cons => simp at len
  | cons x xs ih =>
    cases a with
    | nil => simp at len
    | cons u us =>
      have aux (k : Bool) := ih
        (f := fun ys => f (next x u k :: ys)) (g := fun ys => g (next x u k :: ys))
        (fun _ hy => h _ (.cons x u k hy)) (Nat.succ.inj len)
      exact div_le_div_of_nonneg_right (add_le_add (aux false) (aux true)) (by norm_num)

lemma jconst (len : s.length = a.length) (c : ℝ) : joint s a (fun _ => c) = c := by
  induction s generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => simp at len
    | cons u us => rw [joint, ih (Nat.succ.inj len)]; ring

lemma jadd (s : Config) (a : Action) (f g : Config → ℝ) :
    joint s a (fun y => f y + g y) = joint s a f + joint s a g := by
  induction s generalizing a f g with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => simp [joint]
    | cons u us =>
      have aux (z : State) := ih us (fun ys => f (z :: ys)) (fun ys => g (z :: ys))
      rw [joint, joint, joint, aux, aux]; ring

lemma jscale (s : Config) (a : Action) (r : ℝ) (f : Config → ℝ) :
    joint s a (fun y => r * f y) = r * joint s a f := by
  induction s generalizing a f with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => simp [joint]
    | cons u us =>
      have aux (z : State) := ih us (fun ys => f (z :: ys))
      rw [joint, joint, aux, aux]; ring

lemma meanA (len : s.length = a.length) :
    joint s a atA = after live1 s a / 2 := by
  induction s generalizing a with
  | nil => simp [joint,atA,number,after]
  | cons x xs ih =>
    cases a with
    | nil => simp at len
    | cons u us =>
      have aux (z : State) :
          joint xs us (fun ys => atA (z::ys)) = a1 z + joint xs us atA :=
        (jadd xs us (fun _ => a1 z) atA).trans (by rw [jconst (Nat.succ.inj len)])
      have eq : a1 (next x u false) + a1 (next x u true) = live1 (next x u false) := by
        cases x <;> cases u <;> norm_num [next,a1,live1]
      rw [joint, aux, aux, ih (Nat.succ.inj len), after]
      linarith

lemma all_miss (len : s.length = a.length) :
    (1/2 : ℝ)^s.length ≤ joint s a noA := by
  induction s generalizing a with
  | nil => simp [joint,noA]
  | cons x xs ih =>
    cases a with
    | nil => simp at len
    | cons u us =>
      have aux (z : State) :
          joint xs us (fun ys => noA (z::ys)) = (1-a1 z) * joint xs us noA :=
        jscale xs us (1-a1 z) noA
      have h := ih (Nat.succ.inj len)
      have ht : 0 ≤ joint xs us noA := le_trans (by positivity) h
      have h0 : a1 (next x u false) = 0 := by cases x <;> cases u <;> rfl
      have h1 : 0 ≤ 1 - a1 (next x u true) := by
        cases x <;> cases u <;> norm_num [next,a1]
      rw [joint, aux, aux, h0, List.length_cons, pow_succ]
      linarith only [h, mul_nonneg h1 ht]

end FixedArm

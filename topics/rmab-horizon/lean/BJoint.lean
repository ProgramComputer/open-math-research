import BQuestion

/-! Expected recovery count and probability of simultaneous demand. -/
noncomputable section
namespace Bandit
open State
set_option maxHeartbeats 900000

def miss : State → ℝ
  | A => 0
  | _ => 1

def noneA : Config → ℝ
  | [] => 1
  | x :: xs => miss x * noneA xs

/-- A live output at a coordinate not guaranteed to remain live. -/
def extra : State → Bool → State → ℝ
  | A, false, _ | B, true, _ => 0
  | _, _, y => reward y

def returned : Config → Action → Config → ℝ
  | x :: xs, a :: as, y :: ys => extra x a y + returned xs as ys
  | _, _, ys => live ys

variable {δ : ℝ} {s : Config} {a : Action}

lemma jmono (hv : Valid δ) (len : s.length = a.length) {f g : Config → ℝ}
    (h : ∀ y, y.length = s.length → f y ≤ g y) : joint δ s a f ≤ joint δ s a g := by
  induction s generalizing a f g with
  | nil => exact h [] rfl
  | cons x xs ih =>
    cases a with
    | nil => simp at len
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      have aux (y : State) : row δ x b y * joint δ xs bs (fun ys => f (y :: ys)) ≤
          row δ x b y * joint δ xs bs (fun ys => g (y :: ys)) :=
        mul_le_mul_of_nonneg_left (ih len (fun ys hy => h (y :: ys) (by simp [hy])))
          ((hv.1 x b).1 y)
      exact add_le_add (add_le_add (aux A) (aux B)) (aux D)

lemma jconst (hv : Valid δ) (len : s.length = a.length) (c : ℝ) :
    joint δ s a (fun _ => c) = c := by
  induction s generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => simp at len
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [joint, ih len, step, sum3]
      have eq := (hv.1 x b).2
      unfold sum3 at eq
      rw [← add_mul, ← add_mul, eq, one_mul]

lemma jadd (s : Config) (a : Action) (f g : Config → ℝ) :
    joint δ s a (fun y => f y + g y) = joint δ s a f + joint δ s a g := by
  induction s generalizing a f g with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => simp [joint]
    | cons b bs =>
      have aux (y : State) := ih bs (fun ys => f (y :: ys)) (fun ys => g (y :: ys))
      simp only [joint, step, sum3, aux]
      ring

lemma jscale (s : Config) (a : Action) (c : ℝ) (f : Config → ℝ) :
    joint δ s a (fun y => c * f y) = c * joint δ s a f := by
  induction s generalizing a f with
  | nil => rfl
  | cons x xs ih =>
    cases a with
    | nil => simp [joint]
    | cons b bs =>
      have aux (y : State) := ih bs (fun ys => f (y :: ys))
      simp only [joint, step, sum3, aux]
      ring

lemma jreturned (hv : Valid δ) (hd : 0 < δ) (len : s.length = a.length) :
    joint δ s a (returned s a) ≤ s.length * δ := by
  induction s generalizing a with
  | nil => simp [joint, returned, live]
  | cons x xs ih =>
    cases a with
    | nil => simp at len
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      have aux (y : State) :
          joint δ xs bs (fun ys => returned (x :: xs) (b :: bs) (y :: ys)) =
            extra x b y + joint δ xs bs (returned xs bs) :=
        (jadd xs bs (fun _ => extra x b y) (returned xs bs)).trans
          (by rw [jconst hv len])
      have ex : step δ x b (extra x b) ≤ δ := by
        cases x <;> cases b <;> simp [step, sum3, row, extra, reset, reward] <;> linarith
      have eq := (hv.1 x b).2
      simp only [step, sum3] at eq ex
      simp only [joint, step, sum3, aux, List.length_cons, Nat.cast_succ]
      linarith only [ex, ih len, congrArg (fun r : ℝ => r * joint δ xs bs (returned xs bs)) eq]

lemma jmiss (hd : δ ≤ 1/2) (len : s.length = a.length) :
    (1/2 : ℝ)^s.length ≤ joint δ s a noneA := by
  induction s generalizing a with
  | nil => simp [joint, noneA]
  | cons x xs ih =>
    cases a with
    | nil => simp at len
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      have ex : 1/2 ≤ step δ x b miss := by
        cases x <;> cases b <;> simp [step, sum3, row, reset, miss] <;> linarith
      have aux (y : State) :
          joint δ xs bs (fun ys => noneA (y :: ys)) =
            miss y * joint δ xs bs noneA := jscale xs bs (miss y) noneA
      have h := mul_le_mul (ih len) ex (by norm_num) (le_trans (by positivity) (ih len))
      simp only [joint, step, sum3, aux, List.length_cons, pow_succ]
      simp only [step, sum3] at h
      linarith only [h]

end Bandit

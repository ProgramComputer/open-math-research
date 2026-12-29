import FixedModel

/-!
A stationary policy maintains two cohorts of equal size. A waiting arm
moves to G or H. Either of those states returns to W, and only G needs
a pull. The fallback makes the rule feasible even outside these cohorts.
-/

noncomputable section
namespace FixedArm
open State

private def safeRequest (x : State) : Bool := decide (x = G)

private def safeAction (b : ℕ) (s : Config) : Action :=
  if pulls (s.map safeRequest) ≤ (b : ℝ) then s.map safeRequest
  else List.replicate s.length false

private def safePolicy (b : ℕ) : Policy := fun s => [(safeAction b s, 1)]

private theorem safePassive (k : ℕ) : pulls (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, pulls, ih]

private theorem safeFeasible (b : ℕ) (hb : 0 < b) : Feasible b (safePolicy b) := by
  intro s hs
  constructor
  · simp [safePolicy]
  intro aw haw
  obtain rfl : aw = (safeAction b s, 1) := List.mem_singleton.mp haw
  refine ⟨by norm_num, ?_, ?_⟩
  · unfold safeAction
    split <;> simp [hs]
  · change pulls (safeAction b s) ≤ (b : ℝ)
    unfold safeAction
    split
    · assumption
    · rw [safePassive]
      exact le_of_lt (Nat.cast_pos.mpr hb)

/-- The indices count the W cohort and the combined G,H cohort. -/
private inductive SafeCohorts : ℕ → ℕ → Config → Prop
  | nil : SafeCohorts 0 0 []
  | wait {n m s} : SafeCohorts n m s → SafeCohorts (n+1) m (W :: s)
  | good {n m s} : SafeCohorts n m s → SafeCohorts n (m+1) (G :: s)
  | hold {n m s} : SafeCohorts n m s → SafeCohorts n (m+1) (H :: s)

private theorem safeStart (b : ℕ) : SafeCohorts b b (start b) := by
  have right : SafeCohorts 0 b (List.replicate b G) := by
    induction b with
    | zero => exact .nil
    | succ k ih => rw [List.replicate_succ]; exact .good ih
  have both (n : ℕ) :
      SafeCohorts n b (List.replicate n W ++ List.replicate b G) := by
    induction n with
    | zero => exact right
    | succ k ih => rw [List.replicate_succ, List.cons_append]; exact .wait ih
  exact both b

private theorem safePulls {n m : ℕ} {s : Config} (h : SafeCohorts n m s) :
    pulls (s.map safeRequest) ≤ (m : ℝ) := by
  induction h with
  | nil => simp [pulls]
  | wait _ ih => simpa [pulls, safeRequest] using ih
  | good _ ih =>
    simp only [List.map_cons, pulls, Nat.cast_add, Nat.cast_one]
    change (1 : ℝ) + _ ≤ _
    linarith
  | hold _ ih =>
    simp only [List.map_cons, pulls, Nat.cast_add, Nat.cast_one]
    change (0 : ℝ) + _ ≤ _
    linarith

private theorem safePayment {n m : ℕ} {s : Config} (h : SafeCohorts n m s) :
    payment s (s.map safeRequest) = 7/8 * ((n : ℝ) + m) := by
  induction h with
  | nil => simp [payment]
  | wait _ ih | good _ ih | hold _ ih =>
    simp only [List.map_cons, payment, ih, Nat.cast_add, Nat.cast_one]
    change (7/8 : ℝ) + _ = _
    ring

/-- Every outcome exchanges the two cohort sizes. -/
private theorem safeJoint {n m : ℕ} {s : Config} (h : SafeCohorts n m s)
    (f : Config → ℝ) (c : ℝ) (hf : ∀ ys, SafeCohorts m n ys → f ys = c) :
    joint s (s.map safeRequest) f = c := by
  induction h generalizing f with
  | nil => exact hf [] .nil
  | wait h ih =>
    simp only [List.map_cons, joint]
    erw [ih _ (fun ys hy => hf (H :: ys) (.hold hy)),
      ih _ (fun ys hy => hf (G :: ys) (.good hy))]
    ring
  | good h ih | hold h ih =>
    simp only [List.map_cons, joint]
    erw [ih _ (fun ys hy => hf (W :: ys) (.wait hy))]
    ring

private theorem safeTotal (b t i : ℕ) (s : Config) (h : SafeCohorts b b s) :
    total (fun _ => safePolicy b) t i s = 7/8 * t * ((b : ℝ) + b) := by
  induction t generalizing i s with
  | zero => simp [total]
  | succ t ih =>
    have ha : safeAction b s = s.map safeRequest := ite_eq_left (safePulls h)
    simp only [total, safePolicy, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, one_mul, add_zero, ha]
    rw [safePayment h, safeJoint h _ _ (ih (i+1))]
    push_cast
    ring

/-- A single stationary comparator attains seven eighths at every horizon. -/
theorem benchmark (b : ℕ) (hb : 0 < b) :
    ∃ π : Policy, Feasible b π ∧ ∀ t : ℕ,
      total (fun _ => π) t 0 (start b) = 7/8 * t * (start b).length := by
  refine ⟨safePolicy b, safeFeasible b hb, fun t => ?_⟩
  rw [safeTotal b t 0 _ (safeStart b)]
  simp [start]

end FixedArm

import Init

/-!
Simultaneous replacements for the triangle-cover argument in §6.

A switch with bit x and successor bit y has excess 2 if (x,y) = (1,0),
3 if (x,y) = (0,1), and 0 otherwise. A sink has y = 0. We give three
assignments whose combined excess at each switch is at least five.
The same assignments work before the weights are specified.
-/
namespace TuzaUniform.Switch

universe u v
variable {V : Type u} {W : Type v}

/-- Sum with multiplicity over a list. -/
def total (vertices : List V) (weight : V → Nat) : Nat :=
  (vertices.map weight).sum

@[simp] theorem total_nil (weight : V → Nat) : total [] weight = 0 := rfl
@[simp] theorem total_cons (x : V) (xs : List V) (weight : V → Nat) :
    total (x :: xs) weight = weight x + total xs weight := by simp [total]

theorem total_congr {xs : List V} {f g : V → Nat} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := by rw [total, total, List.map_congr_left h]

theorem total_mono {xs : List V} {f g : V → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem total_const (xs : List V) (c : Nat) :
    total xs (fun _ => c) = c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_succ, Nat.add_comm]

theorem total_add (xs : List V) (f g : V → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_mul (xs : List V) (c : Nat) (f : V → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem total_swap (xs : List V) (ys : List W) (f : V → W → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih => simp only [total_cons, ih, total_add]

theorem le_total {xs : List V} {x : V} (hx : x ∈ xs) (f : V → Nat) :
    f x ≤ total xs f := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst x; rw [total_cons]; omega
    · have := ih h; rw [total_cons]; omega

theorem pair_le_total {xs : List V} {x y : V} (hx : x ∈ xs) (hy : y ∈ xs)
    (hne : x ≠ y) (f : V → Nat) : f x + f y ≤ total xs f := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hx with rfl | hx₁
    · have := le_total ((List.mem_cons.mp hy).resolve_left (Ne.symm hne)) f
      omega
    rcases List.mem_cons.mp hy with rfl | hy₁
    · have := le_total hx₁ f
      omega
    have := ih hx₁ hy₁
    omega

/-- A term supported on one point contributes at most that term. -/
theorem total_single_le {xs : List V} (hxs : xs.Nodup) (a : V) (f : V → Nat)
    (h : ∀ x ∈ xs, x ≠ a → f x = 0) : total xs f ≤ f a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hxs
    rw [total_cons]
    by_cases he : x = a
    · subst a
      have hz : total xs f = total xs (fun _ => 0) := by
        apply total_congr
        intro y hy
        exact h y (by simp [hy]) (by rintro rfl; contradiction)
      simp [hz, total_const]
    · rw [h x (by simp) he, Nat.zero_add]
      exact ih hxs fun y hy => h y (by simp [hy])

theorem total_single {xs : List V} (hxs : xs.Nodup) {a : V} (ha : a ∈ xs)
    (f : V → Nat) (h : ∀ x ∈ xs, x ≠ a → f x = 0) : total xs f = f a :=
  Nat.le_antisymm (total_single_le hxs a f h) (le_total ha f)

/-- Some vertex has at most one predecessor within a nonempty induced
subgraph. The count is unchanged if there are arcs leaving the subgraph. -/
private theorem low_indegree (next : V → Option V) {xs : List V} (hxs : xs.Nodup)
    (hne : xs ≠ []) : ∃ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs,
    next y = some x → next z = some x → y = z := by
  classical
  let edge := fun x y => if next y = some x then 1 else 0
  let deg := fun x => total xs (edge x)
  have bound : total xs deg ≤ xs.length := by
    unfold deg
    rw [total_swap]
    have h : ∀ y ∈ xs, total xs (fun x => edge x y) ≤ 1 := by
      intro y _
      cases he : next y with
      | none => simp [edge, he, total_const]
      | some z =>
        have ht := total_single_le hxs z (fun x => edge x y) (by
          intro x _ hx
          simp [edge, he, Ne.symm hx])
        simpa [edge, he] using ht
    simpa [total_const] using total_mono (g := fun _ => 1) h
  have hsmall : ∃ x ∈ xs, deg x ≤ 1 := by
    apply Classical.byContradiction
    intro h
    have hl : ∀ x ∈ xs, 2 ≤ deg x := by
      intro x hx
      have : ¬ deg x ≤ 1 := fun hx' => h ⟨x, hx, hx'⟩
      omega
    have ht := total_mono (f := fun _ => 2) hl
    rw [total_const] at ht
    have := List.length_pos_iff.mpr hne
    omega
  obtain ⟨x, hx, hd⟩ := hsmall
  refine ⟨x, hx, ?_⟩
  intro y hy z hz fy fz
  apply Classical.byContradiction
  intro h
  have hpair := pair_le_total hy hz h (edge x)
  have he : edge x y = 1 := by simp [edge, fy]
  have he' : edge x z = 1 := by simp [edge, fz]
  unfold deg at hd
  omega

private theorem third_color (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  by_cases h : 0 ≠ a ∧ 0 ≠ b
  · exact ⟨0, h⟩
  by_cases j : 1 ≠ a ∧ 1 ≠ b
  · exact ⟨1, j⟩
  exact ⟨2, by omega⟩

/-- Every loopless partial function has a proper three-coloring on every
finite induced subgraph. Delete a vertex with at most one predecessor.
It has at most two colors to avoid on reinsertion. -/
theorem proper_three (next : V → Option V) (xs : List V) (hxs : xs.Nodup)
    (noLoop : ∀ x ∈ xs, next x ≠ some x) :
    ∃ c : V → Fin 3, ∀ x ∈ xs, ∀ y ∈ xs, next x = some y → c x ≠ c y := by
  classical
  by_cases h : xs = []
  · exact ⟨fun _ => 0, by simp [h]⟩
  obtain ⟨a, ha, pred⟩ := low_indegree next hxs h
  have sub : xs.erase a ⊆ xs := List.erase_subset
  have decrease : (xs.erase a).length < xs.length := by
    rw [List.length_erase_of_mem ha]
    have := List.length_pos_of_mem ha
    omega
  obtain ⟨c, hc⟩ := proper_three next (xs.erase a) (hxs.erase a)
    (fun x hx => noLoop x (sub hx))
  have incoming : ∃ i : Fin 3, ∀ x ∈ xs, next x = some a → c x = i := by
    by_cases hp : ∃ x ∈ xs, next x = some a
    · obtain ⟨x, hx, he⟩ := hp
      exact ⟨c x, fun y hy hf => congrArg c (pred y hy x hx hf he)⟩
    · exact ⟨0, fun x hx he => False.elim (hp ⟨x, hx, he⟩)⟩
  obtain ⟨i, hi⟩ := incoming
  obtain ⟨j, hji, hjo⟩ := third_color i (c ((next a).getD a))
  refine ⟨fun x => if x = a then j else c x, ?_⟩
  intro x hx y hy he
  by_cases hxa : x = a
  · subst x
    have hya : y ≠ a := by rintro rfl; exact noLoop y hy he
    simpa [hya, he] using hjo
  by_cases hya : y = a
  · subst y
    simpa [hxa, hi x hx he] using Ne.symm hji
  simpa [hxa, hya] using hc x ((List.mem_erase_of_ne hxa).mpr hx)
    y ((List.mem_erase_of_ne hya).mpr hy) he
termination_by xs.length


/-- A vertex has forced bit b when following the arrows reaches a sink,
starting that sink at true and alternating backwards. -/
private inductive Forced (next : V → Option V) : V → Bool → Prop where
  | sink {x} : next x = none → Forced next x true
  | back {x y b} : next x = some y → Forced next y b → Forced next x (!b)

private theorem forced_unique {next : V → Option V} {x : V} {a b : Bool}
    (h : Forced next x a) (k : Forced next x b) : a = b := by
  induction h generalizing b with
  | sink hx =>
    cases k with
    | sink => rfl
    | back hy _ => simp [hx] at hy
  | back hx _ ih =>
    cases k with
    | sink hy => simp [hx] at hy
    | back hy h =>
      rw [hx] at hy
      cases hy
      exact congrArg Bool.not (ih h)

private theorem forced_iff {next : V → Option V} {x y : V} (h : next x = some y) :
    (∃ b, Forced next x b) ↔ (∃ b, Forced next y b) := by
  constructor
  · rintro ⟨_, k⟩
    cases k with
    | sink hx => simp [h] at hx
    | back hx hy =>
      rw [h] at hx
      cases hx
      exact ⟨_, hy⟩
  · rintro ⟨b, k⟩
    exact ⟨!b, .back h k⟩

/-- A missing successor contributes the bit zero. -/
def successorBit (next : V → Option V) (bits : V → Bool) (x : V) : Bool :=
  match next x with
  | none => false
  | some y => bits y

/-- Excess at a designated root. The two unequal cases correspond to
outside occupancies one and three, in that order. -/
def excess (x y : Bool) : Nat :=
  match x, y with
  | true, false => 2
  | false, true => 3
  | _, _ => 0

def earnings (next : V → Option V) (bits : V → Bool) (x : V) : Nat :=
  excess (bits x) (successorBit next bits x)

private theorem color_rewards : ∀ x y : Fin 3, x ≠ y →
    excess (x == 0) (y == 0) + excess (x == 1) (y == 1) +
    excess (x == 2) (y == 2) = 5 := by decide

/-- One of three simultaneous assignments is chosen later, after adding
all local rewards. In a sink basin they all alternate. Elsewhere assignment
i switches precisely color i. On each arc across distinct colors, the
three rewards are 2, 3, 0 in some order. -/
theorem three_plans (next : V → Option V) (xs : List V) (hxs : xs.Nodup)
    (noLoop : ∀ x ∈ xs, next x ≠ some x)
    (closed : ∀ x ∈ xs, ∀ y, next x = some y → y ∈ xs) :
    ∃ plan : Fin 3 → V → Bool, ∀ x ∈ xs,
      5 ≤ earnings next (plan 0) x + earnings next (plan 1) x + earnings next (plan 2) x := by
  classical
  obtain ⟨color, hcolor⟩ := proper_three next xs hxs noLoop
  let plan := fun (i : Fin 3) (x : V) =>
    if h : ∃ b, Forced next x b then Classical.choose h else color x == i
  have fixed : ∀ x b, Forced next x b → ∀ i, plan i x = b := by
    intro x b h i
    have ht : ∃ a, Forced next x a := ⟨b, h⟩
    simp only [plan, dite_eq_left ht]
    exact forced_unique (Classical.choose_spec ht) h
  refine ⟨plan, ?_⟩
  intro x hx
  cases he : next x with
  | none =>
    have hf := fixed x true (.sink he)
    simp [earnings, successorBit, he, hf, excess]
  | some y =>
    by_cases h : ∃ b, Forced next y b
    · obtain ⟨b, hb⟩ := h
      have hy := fixed y b hb
      have hx' := fixed x (!b) (.back he hb)
      cases b <;> simp [earnings, successorBit, he, hx', hy, excess]
    · have hn : ¬ ∃ b, Forced next x b := fun k => h ((forced_iff he).mp k)
      have hc := hcolor x hx y (closed x hx y he) he
      simp only [earnings, successorBit, he, plan, dite_eq_right hn, dite_eq_right h]
      exact Nat.le_of_eq (color_rewards _ _ hc).symm

/-- The best of the three plans attains at least 5/3 per unit of
nonnegative integral weight, including sinks and directed two-cycles. -/
theorem weighted_switches (next : V → Option V) (xs : List V) (hxs : xs.Nodup)
    (noLoop : ∀ x ∈ xs, next x ≠ some x)
    (closed : ∀ x ∈ xs, ∀ y, next x = some y → y ∈ xs) (weight : V → Nat) :
    ∃ bits : V → Bool, 5 * total xs weight ≤
      3 * total xs (fun x => weight x * earnings next bits x) := by
  obtain ⟨p, hp⟩ := three_plans next xs hxs noLoop closed
  let pay (i : Fin 3) x := weight x * earnings next (p i) x
  have bound : 5 * total xs weight ≤
      total xs (pay 0) + total xs (pay 1) + total xs (pay 2) := by
    rw [← total_mul, ← total_add, ← total_add]
    apply total_mono
    intro x hx
    simpa only [pay, Nat.mul_add, Nat.mul_comm 5] using Nat.mul_le_mul_left (weight x) (hp x hx)
  have h : 5 * total xs weight ≤ 3 * total xs (pay 0) ∨
      5 * total xs weight ≤ 3 * total xs (pay 1) ∨
      5 * total xs weight ≤ 3 * total xs (pay 2) := by omega
  rcases h with h | h | h
  · exact ⟨p 0, h⟩
  · exact ⟨p 1, h⟩
  · exact ⟨p 2, h⟩

/-- The unweighted inequality used in §6. -/
theorem simultaneous_switches (next : V → Option V) (xs : List V) (hxs : xs.Nodup)
    (noLoop : ∀ x ∈ xs, next x ≠ some x)
    (closed : ∀ x ∈ xs, ∀ y, next x = some y → y ∈ xs) :
    ∃ bits : V → Bool, 5 * xs.length ≤ 3 * total xs (earnings next bits) := by
  simpa [total_const] using weighted_switches next xs hxs noLoop closed (fun _ => 1)

end TuzaUniform.Switch

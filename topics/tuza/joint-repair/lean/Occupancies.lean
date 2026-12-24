import Switches

/-!
From edge counts to simultaneous switches, §6.

The two types V and R index the remaining edge-disjoint family F and
the original roots O. In a graph application use subtypes of F and O.
The input is the effect of each individual switch, additive for all
subsets, together with the independent bounds on outside occupancies.
Neither a directed graph nor injectivity of the designations is assumed.
-/
namespace TuzaUniform.Switch

universe u v
variable {V : Type u} {R : Type v}

/-- Number contributed by a marked switch when the bit is on. -/
def selected (bits mark : V → Bool) (x : V) := (bits x && mark x).toNat

/-- Each replacement may remove one gate on r, add one side, do both
or do neither. The last two equal-change cases cancel in the net counts. -/
theorem net_balance (xs : List V) (bits removes adds : V → Bool) (before after : Nat)
    (balance : after + total xs (selected bits removes) =
      before + total xs (selected bits adds)) :
    after + total xs (selected bits (fun x => removes x && !adds x)) =
      before + total xs (selected bits (fun x => adds x && !removes x)) := by
  have localEq : total xs
      (fun x => selected bits removes x + selected bits (fun y => adds y && !removes y) x) =
      total xs
      (fun x => selected bits adds x + selected bits (fun y => removes y && !adds y) x) := by
    apply total_congr
    intro x _
    simp only [selected]
    cases bits x <;> cases removes x <;> cases adds x <;> rfl
  rw [total_add, total_add] at localEq
  omega

/-- The input at a root. The unpaired saturated roots with at most one
port have already been processed. No remaining page loses a gate there.
The gain and loss flags are for *net* changes. -/
structure Replacements (V : Type u) (R : Type v) where
  pages : List V
  nodup : pages.Nodup
  allPages : ∀ x, x ∈ pages
  paired : R → Bool
  ports : R → Nat
  before : R → Nat
  after : (V → Bool) → R → Nat
  loss : R → V → Bool
  gain : R → V → Bool
  disjoint : ∀ r x, loss r x = true → gain r x = false
  balance : ∀ bits r, after bits r + total pages (selected bits (loss r)) =
    before r + total pages (selected bits (gain r))
  positive : ∀ bits r, 1 ≤ after bits r
  room : ∀ bits r, after bits r + ports r ≤ 3
  excluded : ∀ r, paired r = false → before r + ports r = 3 → ports r ≤ 1 →
    ∀ x, loss r x = false
  witness : ∀ x, ∃ r, paired r = false ∧ loss r x = true

/-- Twice the excess E at one root in §6. -/
def twiceExcess (paired : Bool) (ports outside : Nat) : Nat :=
  if paired then 0
  else if ports = 0 then
    if outside = 1 then 4 else if outside = 3 then 6 else 0
  else if ports = 1 ∧ outside = 2 then 1 else 0

namespace Replacements
variable (A : Replacements V R)

/-- Switch precisely the net losses at this root. -/
theorem loss_bound (r : R) :
    1 + total A.pages (fun x => (A.loss r x).toNat) ≤ A.before r := by
  have h := A.balance (A.loss r) r
  have hl : selected (A.loss r) (A.loss r) = fun x => (A.loss r x).toNat := by
    funext x
    simp [selected]
  have hg : selected (A.loss r) (A.gain r) = fun _ => 0 := by
    funext x
    cases he : A.loss r x with
    | false => simp [selected, he]
    | true => simp [selected, he, A.disjoint r x he]
  rw [hl, hg, total_const, Nat.zero_mul, Nat.add_zero] at h
  have := A.positive (A.loss r) r
  omega

/-- Switching all net gains cannot overfill the root. -/
theorem gain_bound (r : R) :
    A.before r + total A.pages (fun x => (A.gain r x).toNat) + A.ports r ≤ 3 := by
  have h := A.balance (A.gain r) r
  have hg : selected (A.gain r) (A.gain r) = fun x => (A.gain r x).toNat := by
    funext x
    simp [selected]
  have hl : selected (A.gain r) (A.loss r) = fun _ => 0 := by
    funext x
    cases he : A.loss r x with
    | false => simp [selected, he]
    | true => simp [selected, he, A.disjoint r x he]
  rw [hl, hg, total_const, Nat.zero_mul, Nat.add_zero] at h
  have := A.room (A.gain r) r
  omega

/-- A saturated root from the first purchase cannot change. -/
theorem frozen (r : R) (hp : A.paired r = false)
    (hs : A.before r + A.ports r = 3) (hi : A.ports r ≤ 1) (bits : V → Bool) :
    A.after bits r = A.before r := by
  have h := A.balance bits r
  have hl : selected bits (A.loss r) = fun _ => 0 := by
    funext x
    simp [selected, A.excluded r hp hs hi x]
  rw [hl, total_const] at h
  have := A.room bits r
  omega

/-- Select an unpaired root losing one net gate for each switch. -/
noncomputable def root (x : V) : R := Classical.choose (A.witness x)

theorem unpaired (x : V) : A.paired (A.root x) = false :=
  (Classical.choose_spec (A.witness x)).1

theorem loses (x : V) : A.loss (A.root x) x = true :=
  (Classical.choose_spec (A.witness x)).2

theorem shape (x : V) : A.before (A.root x) = 2 ∧ A.ports (A.root x) = 0 := by
  have h := le_total (A.allPages x) (fun y => (A.loss (A.root x) y).toNat)
  rw [A.loses, Bool.toNat_true] at h
  have hl := A.loss_bound (A.root x)
  have hg := A.gain_bound (A.root x)
  have hn : A.before (A.root x) + A.ports (A.root x) ≠ 3 := by
    intro hs
    have he := A.excluded (A.root x) (A.unpaired x) hs (by omega) x
    rw [A.loses] at he
    contradiction
  omega

theorem loss_unique (x y : V) (hy : A.loss (A.root x) y = true) : y = x := by
  apply Classical.byContradiction
  intro hn
  have hp := pair_le_total (A.allPages y) (A.allPages x) hn
    (fun z => (A.loss (A.root x) z).toNat)
  simp only [hy, A.loses, Bool.toNat_true] at hp
  have h := A.loss_bound (A.root x)
  have := (A.shape x).1
  omega

theorem root_injective {x y : V} (h : A.root x = A.root y) : x = y := by
  exact A.loss_unique y x (h ▸ A.loses x)

theorem gain_unique (x y z : V) (hy : A.gain (A.root x) y = true)
    (hz : A.gain (A.root x) z = true) : y = z := by
  apply Classical.byContradiction
  intro hn
  have hp := pair_le_total (A.allPages y) (A.allPages z) hn
    (fun w => (A.gain (A.root x) w).toNat)
  simp only [hy, hz, Bool.toNat_true] at hp
  have h := A.gain_bound (A.root x)
  have := (A.shape x).1
  omega

/-- The unique net gain, if any, at x's designated root. -/
noncomputable def next (x : V) : Option V := by
  classical
  exact if h : ∃ y, A.gain (A.root x) y = true then some (Classical.choose h) else none

theorem next_iff (x y : V) : A.next x = some y ↔ A.gain (A.root x) y = true := by
  classical
  unfold next
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact Classical.choose_spec h
    · exact A.gain_unique x _ y (Classical.choose_spec h)
  · rename_i h
    exact ⟨fun he => by contradiction, fun hg => False.elim (h ⟨y, hg⟩)⟩

theorem no_loop (x : V) : A.next x ≠ some x := by
  intro h
  have hg := (A.next_iff _ _).mp h
  rw [A.disjoint _ _ (A.loses x)] at hg
  contradiction

/-- The exact change in outside occupancy. Written without subtraction,
this is B = 2 - X (sink) or B = 2 - X + Y (one successor). -/
theorem switched (bits : V → Bool) (x : V) :
    A.after bits (A.root x) + (bits x).toNat =
      2 + (successorBit A.next bits x).toNat := by
  have h := A.balance bits (A.root x)
  have hl : total A.pages (selected bits (A.loss (A.root x))) = (bits x).toNat := by
    rw [total_single A.nodup (A.allPages x)]
    · simp [selected, A.loses]
    · intro y _ hn
      have hy : A.loss (A.root x) y ≠ true := fun he => hn (A.loss_unique x y he)
      simp [selected, Bool.eq_false_iff.mpr hy]
  have hg : total A.pages (selected bits (A.gain (A.root x))) =
      (successorBit A.next bits x).toNat := by
    cases he : A.next x with
    | none =>
      have hz : selected bits (A.gain (A.root x)) = fun _ => 0 := by
        funext y
        have hy : A.gain (A.root x) y ≠ true := by
          intro h'
          have := (A.next_iff _ _).mpr h'
          simp [he] at this
        simp [selected, Bool.eq_false_iff.mpr hy]
      simp [hz, total_const, successorBit, he]
    | some y =>
      rw [total_single A.nodup (A.allPages y)]
      · simp [selected, (A.next_iff _ _).mp he, successorBit, he]
      · intro z _ hn
        have hz : A.gain (A.root x) z ≠ true := fun h' =>
          hn (A.gain_unique x z y h' ((A.next_iff _ _).mp he))
        simp [selected, Bool.eq_false_iff.mpr hz]
  rw [hl, hg, (A.shape x).1] at h
  exact h

noncomputable def available (bits : V → Bool) (r : R) : Nat :=
  twiceExcess (A.paired r) (A.ports r) (A.after bits r)

theorem available_at_root (bits : V → Bool) (x : V) :
    A.available bits (A.root x) = 2 * earnings A.next bits x := by
  have h := A.switched bits x
  unfold available earnings
  rw [A.unpaired, (A.shape x).2]
  revert h
  cases bits x <;> cases successorBit A.next bits x <;>
    simp [twiceExcess, excess] <;> grind

/-- The first-stage charge at one root. It is three bases with no port
and a single edge with one port, each as an upper bound. -/
def firstPrice (r : R) : Nat :=
  if A.paired r = false ∧ A.before r + A.ports r = 3 then
    if A.ports r = 0 then 3 else if A.ports r = 1 then 1 else 0
  else 0

/-- Count the zero-port saturated unpaired roots. -/
def fullZero (r : R) : Nat :=
  if A.paired r = false ∧ A.before r = 3 ∧ A.ports r = 0 then 1 else 0

theorem first_paid (r : R) (bits : V → Bool) :
    A.firstPrice r + 3 * A.fullZero r ≤ A.available bits r := by
  by_cases h : A.paired r = false ∧ A.before r + A.ports r = 3 ∧ A.ports r ≤ 1
  · obtain ⟨hp, hs, hi⟩ := h
    have hf := A.frozen r hp hs hi bits
    have hcases : (A.ports r = 0 ∧ A.before r = 3) ∨
        (A.ports r = 1 ∧ A.before r = 2) := by omega
    rcases hcases with ⟨hi', hb⟩ | ⟨hi', hb⟩ <;>
      simp [firstPrice, fullZero, hp, available, twiceExcess, hf, hi', hb]
  · unfold firstPrice fullZero
    grind

/-- The witnesses are all distinct and avoid the saturated roots. Thus
the two purchases can charge one and the same table of excesses. -/
theorem paid_together (roots : List R) (distinct : roots.Nodup)
    (allRoots : ∀ r, r ∈ roots) (bits : V → Bool) :
    total roots A.firstPrice + 3 * total roots A.fullZero +
    2 * total A.pages (earnings A.next bits) ≤ total roots (A.available bits) := by
  classical
  let debit := fun (r : R) (x : V) =>
    if A.root x = r then 2 * earnings A.next bits x else 0
  have localBound : ∀ r ∈ roots, A.firstPrice r + 3 * A.fullZero r +
      total A.pages (debit r) ≤ A.available bits r := by
    intro r _
    by_cases h : ∃ x, A.root x = r
    · obtain ⟨x, rfl⟩ := h
      rw [total_single A.nodup (A.allPages x)]
      · simp [firstPrice, fullZero, (A.shape x).1, (A.shape x).2,
          debit, A.available_at_root]
      · intro y _ hy
        have hn : A.root y ≠ A.root x := fun he => hy (A.root_injective he)
        simp [debit, hn]
    · have hz : debit r = fun _ => 0 := by
        funext x
        have hn : A.root x ≠ r := fun he => h ⟨x, he⟩
        simp [debit, hn]
      simpa [hz, total_const] using A.first_paid r bits
  have paid := total_mono (xs := roots)
    (f := fun r => A.firstPrice r + 3 * A.fullZero r + total A.pages (debit r)) localBound
  rw [total_add, total_add, total_mul, total_swap] at paid
  have sums : total A.pages (fun x => total roots (fun r => debit r x)) =
      total A.pages (fun x => 2 * earnings A.next bits x) := by
    apply total_congr
    intro x _
    rw [total_single distinct (allRoots (A.root x))]
    · simp [debit]
    · intro r _ hr
      simp [debit, Ne.symm hr]
  rw [sums, total_mul] at paid
  exact paid

/-- The paper needs the charge 3 per page and no slack. Here the exact
5/3 estimate keeps an additional 1/3 per page, and each zero-port
saturated unpaired root leaves three further units. -/
theorem choose_paid (roots : List R) (distinct : roots.Nodup)
    (allRoots : ∀ r, r ∈ roots) :
    ∃ bits : V → Bool,
      3 * (total roots A.firstPrice + 3 * A.pages.length) +
      A.pages.length + 9 * total roots A.fullZero ≤
      3 * total roots (A.available bits) := by
  obtain ⟨bits, h⟩ := simultaneous_switches A.next A.pages A.nodup
    (fun x _ => A.no_loop x) (fun _ _ y _ => A.allPages y)
  have h' := A.paid_together roots distinct allRoots bits
  exact ⟨bits, by omega⟩

end Replacements
end TuzaUniform.Switch

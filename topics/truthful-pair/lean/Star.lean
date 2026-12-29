import FacilityClaim
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The lower bound needs a finite metric containing a four-leaf star and
points realizing every strict order on its leaves. The extra distances
are given directly, so no shortest-path construction is needed. -/

noncomputable section
namespace TwoFacility.Star

abbrev Site := Fin 4
abbrev Rank := {f : Site → Site // Function.Injective f}
abbrev Point := (Option Site) ⊕ Rank

def z : Point := .inl none
def leaf (i : Site) : Point := .inl (some i)

private def radius (ε : ℝ) : Option Site → ℝ
  | none => 0
  | some i => 1 + i.val * ε

/-- A report is at distance four from the center. Its distance to a leaf
increases by a quarter per rank, counting from zero. -/
private def offset (p : Rank) : Option Site → ℝ
  | none => 0
  | some i => (p.val i).val / (4 : ℝ)

private def length (ε : ℝ) : Point → Point → ℝ
  | .inl x, .inl y => radius ε x + radius ε y
  | .inl x, .inr p | .inr p, .inl x => 4 + offset p x
  | .inr _, .inr _ => 2

def dist (ε : ℝ) (x y : Point) : ℝ := if x = y then 0 else length ε x y

theorem inj : Function.Injective leaf := by
  intro i j h
  exact Option.some.inj (Sum.inl.inj h)

theorem center (ε : ℝ) (i : Site) : dist ε z (leaf i) = 1 + i.val * ε := by
  simp [dist, z, leaf, length, radius]

theorem leaves (ε : ℝ) {i j : Site} (h : i ≠ j) :
    dist ε (leaf i) (leaf j) = (1 + i.val * ε) + (1 + j.val * ε) := by
  rw [dist, ite_eq_right (inj.ne h)]
  rfl

@[simp] theorem self (ε : ℝ) (x : Point) : dist ε x x = 0 := ite_eq_left rfl

theorem symm (ε : ℝ) (x y : Point) : dist ε x y = dist ε y x := by
  by_cases h : x = y
  · rw [h]
  rw [dist, dist, ite_eq_right h, ite_eq_right (Ne.symm h)]
  cases x <;> cases y <;> simp only [length, add_comm]

variable {ε : ℝ}

private theorem spoke_bound (hp : 0 < ε) (i : Site) :
    1 ≤ 1 + (i.val : ℝ) * ε :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.le)

theorem one_le (hp : 0 < ε) (i : Site) : 1 ≤ dist ε z (leaf i) := by
  rw [center]
  exact spoke_bound hp i

theorem two_le (hp : 0 < ε) {i j : Site} (h : i ≠ j) : 2 ≤ dist ε (leaf i) (leaf j) := by
  rw [leaves ε h]
  linarith [spoke_bound hp i, spoke_bound hp j]

private theorem radius_nd (hp : 0 < ε) (x : Option Site) : 0 ≤ radius ε x := by
  cases x with
  | none => exact le_rfl
  | some i => exact zero_le_one.trans (spoke_bound hp i)

private theorem radius_bound (hp : 0 < ε) (hs : ε < 1 / 4) (x : Option Site) :
    radius ε x ≤ 2 := by
  cases x with
  | none => norm_num [radius]
  | some i =>
    have h : (i.val : ℝ) < 4 := by exact_mod_cast i.isLt
    rw [radius]
    linarith [mul_lt_mul_of_pos_right h hp]

private theorem offset_nd (p : Rank) (x : Option Site) : 0 ≤ offset p x := by
  cases x with
  | none => exact le_rfl
  | some i => exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

private theorem offset_bound (p : Rank) (x : Option Site) : offset p x ≤ 1 := by
  cases x with
  | none => exact zero_le_one
  | some i =>
    have h : ((p.val i).val : ℝ) < 4 := by exact_mod_cast (p.val i).isLt
    rw [offset]
    linarith

private theorem offset_radius (hp : 0 < ε) (p : Rank) (x : Option Site) :
    offset p x ≤ radius ε x := by
  cases x with
  | none => exact le_rfl
  | some i => exact (offset_bound p _).trans (spoke_bound hp i)

private theorem length_pos (hp : 0 < ε) {x y : Point} (h : x ≠ y) :
    0 < length ε x y := by
  rcases x with x | p <;> rcases y with y | q <;> rw [length]
  · cases x with
    | none =>
      cases y with
      | none => exact False.elim (h rfl)
      | some j => rw [radius, radius]; linarith [spoke_bound hp j]
    | some i => rw [radius]; linarith [spoke_bound hp i, radius_nd hp y]
  · linarith [offset_nd q x]
  · linarith [offset_nd p y]
  · norm_num

theorem nd (hp : 0 < ε) (x y : Point) : 0 ≤ dist ε x y := by
  by_cases h : x = y
  · rw [h, self]
  rw [dist, ite_eq_right h]
  exact (length_pos hp h).le

theorem zero (hp : 0 < ε) (x y : Point) : dist ε x y = 0 ↔ x = y := by
  refine ⟨fun e => ?_, fun h => by rw [h, self]⟩
  by_contra h
  rw [dist, ite_eq_right h] at e
  exact (length_pos hp h).ne' e

/- Each spoke has length less than two. Each report offset is smaller
than one and no greater than the corresponding spoke length. These
bounds control the triangles with one or two report points. -/
private theorem length_tri (hp : 0 < ε) (hs : ε < 1 / 4) (x y w : Point) :
    length ε x w ≤ length ε x y + length ε y w := by
  rcases x with x | p <;> rcases y with y | q <;> rcases w with w | r <;> simp only [length]
  · linarith [radius_nd hp y]
  · linarith [offset_radius hp r x, radius_nd hp y, offset_nd r y]
  · linarith [radius_bound hp hs x, radius_bound hp hs w, offset_nd q x, offset_nd q w]
  · linarith [offset_bound r x, offset_nd q x]
  · linarith [offset_radius hp p w, radius_nd hp y, offset_nd p y]
  · linarith [offset_nd p y, offset_nd r y]
  · linarith [offset_bound p w, offset_nd q w]
  · norm_num

theorem tri (hp : 0 < ε) (hs : ε < 1 / 4) (x y w : Point) :
    dist ε x w ≤ dist ε x y + dist ε y w := by
  by_cases hxy : x = y
  · rw [hxy, self, zero_add]
  by_cases hyw : y = w
  · rw [hyw, self, add_zero]
  by_cases hxw : x = w
  · rw [hxw, self]
    exact add_nonneg (nd hp _ _) (nd hp _ _)
  simp only [dist, ite_eq_right hxy, ite_eq_right hyw, ite_eq_right hxw]
  exact length_tri hp hs _ _ _

theorem center_lt (hp : 0 < ε) {i j : Site} (h : i < j) :
    dist ε z (leaf i) < dist ε z (leaf j) := by
  rw [center, center]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp h)) hp) _

theorem leaf_lt (hp : 0 < ε) {k i j : Site} (h : i < j) (hj : k ≠ j) :
    dist ε (leaf k) (leaf i) < dist ε (leaf k) (leaf j) := by
  by_cases hi : k = i
  · rw [← hi, self]
    linarith [two_le hp hj]
  have hc := center_lt hp h
  rw [center, center] at hc
  rw [leaves ε hi, leaves ε hj]
  exact add_lt_add_right hc _

private theorem report (ε : ℝ) (p : Rank) (i : Site) :
    dist ε (.inr p) (leaf i) = 4 + (p.val i).val / (4 : ℝ) := by
  simp [dist, leaf, length, offset]

theorem strict (hp : 0 < ε) (u : Point) (i j : Site) :
    dist ε u (leaf i) = dist ε u (leaf j) → i = j := by
  intro e
  rcases u with (_ | k) | p
  · rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((center_lt hp h).ne e)
    · exact h
    · exact False.elim ((center_lt hp h).ne e.symm)
  · change dist ε (leaf k) (leaf i) = dist ε (leaf k) (leaf j) at e
    by_cases hi : k = i
    · rw [← hi, self] at e
      exact hi.symm.trans (inj ((zero hp _ _).mp e.symm))
    by_cases hj : k = j
    · rw [← hj, self] at e
      exact (inj ((zero hp _ _).mp e)).symm.trans hj
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((leaf_lt hp h hj).ne e)
    · exact h
    · exact False.elim ((leaf_lt hp h hi).ne e.symm)
  · rw [report, report] at e
    apply p.property
    apply Fin.ext
    have he : ((p.val i).val : ℝ) = (p.val j).val := by linarith
    exact_mod_cast he

private def order (a b c i : Site) : Site :=
  if i = a then 0 else if i = b then 1 else if i = c then 2 else 3

private theorem order_inj : ∀ a b c : Site, a ≠ b → b ≠ c → a ≠ c →
    ∀ i j : Site, order a b c i = order a b c j → i = j := by decide

theorem rich (ε : ℝ) : ∀ a b c : Site, a ≠ b → b ≠ c → a ≠ c →
    ∃ u : Point, dist ε u (leaf a) < dist ε u (leaf b) ∧
      dist ε u (leaf b) < dist ε u (leaf c) ∧
      ∀ k : Site, k ≠ a → k ≠ b → k ≠ c → dist ε u (leaf c) < dist ε u (leaf k) := by
  intro a b c hab hbc hac
  let p : Rank := ⟨order a b c, fun {_ _} => order_inj a b c hab hbc hac _ _⟩
  refine ⟨.inr p, ?_, ?_, ?_⟩
  · norm_num [report, p, order, Ne.symm hab]
  · norm_num [report, p, order, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  · intro k hka hkb hkc
    norm_num [report, p, order, Ne.symm hac, Ne.symm hbc, hka, hkb, hkc]

end TwoFacility.Star
end

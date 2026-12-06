import SixTransfer
import Mathlib.Tactic.Ring

namespace Free

open Polynomial
open scoped Classical
open Six (State Poly grid Valid)

noncomputable section

/-- Packings of vertex-disjoint nonempty connected edge sets, without a size cap. -/
def boards (n : ℕ) : Finset Six.Packing :=
  (grid n).powerset.powerset.filter Valid

def poly (n : ℕ) : ℝ[X] := ∑ p ∈ boards n, X ^ p.card

theorem poly_eq_capped (n s : ℕ) (h : (grid n).card ≤ s) : poly n = Six.poly s n := by
  unfold poly Six.poly
  congr 1
  ext p
  simp only [boards, Six.boards, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun hp => ⟨hp.1, hp.2, ?_⟩, fun hp => ⟨hp.1, hp.2.1⟩⟩
  intro a ha
  exact (Finset.card_le_card (Finset.mem_powerset.mp (hp.1 ha))).trans h

/-- The number of active edges is a sufficient upper bound for each active piece. -/
def mass : State → ℕ
  | .split a b => a + b
  | .joint k => k

theorem cap_of_mass (u : State) {s : ℕ} (h : mass u ≤ s) : u.cap s = true := by
  cases u <;> simp [mass, State.cap] at * <;> omega

theorem mass_flip (u : State) : mass u.flip = mass u := by
  cases u <;> simp [mass, State.flip, Nat.add_comm]

theorem mass_slide_none (u : State) : mass (u.slide false).1 ≤ mass u := by
  cases u <;> simp [mass, State.slide]

theorem mass_slide_some (u : State) : mass (u.slide true).1 = mass u + 1 := by
  cases u with
  | split a b => simp [mass, State.slide]; omega
  | joint k => rfl

theorem mass_link (u : State) : mass u.link = mass u + 1 := by
  cases u <;> rfl

def bridge (f : State → Poly) (u : State) : Poly := f u + f u.link

def move (f : State → Poly) (u : State) : Poly :=
  X ^ (u.slide false).2 * f (u.slide false).1 + f (u.slide true).1

def transfer (f : State → Poly) (u : State) : Poly :=
  move (fun v => move (fun w => bridge f w.flip) v.flip) u

def future : ℕ → State → Poly
  | 0, u => X ^ u.finish
  | n+1, u => transfer (future n) u

theorem bridge_eq {s b : ℕ} {f g : State → Poly}
    (h : ∀ u, mass u ≤ b → f u = g u) (u : State)
    (hu : mass u + 1 ≤ b) (hb : b ≤ s) : Six.bridge s f u = bridge g u := by
  have hl : mass u.link ≤ b := by rw [mass_link]; exact hu
  simp [Six.bridge, bridge, Six.accept, cap_of_mass _ (hl.trans hb),
    h u (by omega), h u.link hl]

theorem move_eq {s b : ℕ} {f g : State → Poly}
    (h : ∀ u, mass u ≤ b → f u = g u) (u : State)
    (hu : mass u + 1 ≤ b) (hb : b ≤ s) : Six.move s f u = move g u := by
  have hn : mass (u.slide false).1 ≤ b := (mass_slide_none u).trans (by omega)
  have hs : mass (u.slide true).1 ≤ b := by rw [mass_slide_some]; exact hu
  simp [Six.move, move, Six.accept, cap_of_mass _ (hs.trans hb), h _ hn, h _ hs]

theorem transfer_eq {s b : ℕ} {f g : State → Poly}
    (h : ∀ u, mass u ≤ b → f u = g u) (u : State)
    (hu : mass u + 3 ≤ b) (hb : b ≤ s) : Six.transfer s f u = transfer g u := by
  unfold Six.transfer transfer
  apply move_eq (b := mass u + 1) _ _ (by omega) (by omega)
  intro v hv
  apply move_eq (b := mass u + 2) _ _ (by rw [mass_flip]; omega) (by omega)
  intro w hw
  apply bridge_eq h _ _ hb
  rw [mass_flip]
  omega

theorem future_eq (s n : ℕ) (u : State) (h : mass u + 3*n ≤ s) :
    Six.future s n u = future n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Six.future, future]
    exact transfer_eq (b := mass u + 3) (fun v hv => ih v (by omega)) u
      (by omega) (by omega)

theorem poly_zero : poly 0 = 1 := by
  rw [poly_eq_capped 0 0 (by simp [grid]), Six.poly_output]
  rfl

theorem poly_succ (n : ℕ) : poly (n+1) = bridge (future n) (.split 0 0) := by
  let s := (grid (n+1)).card + 3*n + 1
  rw [poly_eq_capped (n+1) s (by dsimp [s]; omega), Six.poly_output, Six.output]
  apply bridge_eq (b := 1) _ _ (by decide) (by dsimp [s]; omega)
  intro u hu
  exact future_eq s n u (by dsimp [s]; omega)

structure Row where
  empty : Poly
  single : Poly
  separate : Poly
  joined : Poly

def advance (v : Row) : Row where
  empty := v.empty + 2*v.single + v.separate + 4*v.joined
  single := X*v.empty + (1+X)*v.single + v.separate + (2+2*X)*v.joined
  separate := X^2*v.empty + 2*X*v.single + v.separate + (1+2*X+X^2)*v.joined
  joined := X*v.empty + 2*v.single + (4+X)*v.joined

def row : ℕ → Row
  | 0 => ⟨1, X, X^2, X⟩
  | n+1 => advance (row n)

/-- A state retains only connectivity and whether each separate part has an edge. -/
def read (v : Row) : State → Poly
  | .split 0 0 => v.empty
  | .split 0 (_+1) => v.single
  | .split (_+1) 0 => v.single
  | .split (_+1) (_+1) => v.separate
  | .joint _ => v.joined

def good : State → Prop
  | .split _ _ => True
  | .joint k => 0 < k

theorem future_read (n : ℕ) (u : State) (hu : good u) :
    future n u = read (row n) u := by
  induction n generalizing u with
  | zero =>
    cases u with
    | split a b => cases a <;> cases b <;> simp [future, State.finish, read, row]
    | joint k => simp [future, State.finish, read, row]
  | succ n ih =>
    rw [future, row]
    have hs (a b : ℕ) := ih (.split a b) trivial
    have hj (k : ℕ) := ih (.joint (k+1)) (by exact Nat.zero_lt_succ k)
    cases u with
    | split a b =>
      cases a <;> cases b <;>
        simp [transfer, move, bridge, State.slide, State.flip, State.link, read, advance]
      all_goals simp only [hs, hj, read]; ring
    | joint k =>
      cases k with
      | zero => simp [good] at hu
      | succ k =>
        simp [transfer, move, bridge, State.slide, State.flip, State.link, read, advance]
        simp only [hs, hj, read]
        ring

theorem poly_row (n : ℕ) : poly (n+1) = (row n).empty + (row n).joined := by
  rw [poly_succ, bridge]
  change future n (.split 0 0) + future n (.joint 1) = _
  rw [future_read n _ (by trivial), future_read n _ (by simp [good])]
  rfl

end
end Free

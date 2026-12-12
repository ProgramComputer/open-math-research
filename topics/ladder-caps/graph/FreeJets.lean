import LadderMarkJets

namespace LadderMark

open Polynomial

def ordinaries : List Ordinary := [.empty, .single, .separate, .joined]

def getFour {A : Type*} [Zero A] (l : List A) (s : Ordinary) : A :=
  l[s.idx]?.getD 0

theorem getFour_map (f : Ordinary → Jet) (s : Ordinary) :
    getFour (ordinaries.map f) s = f s := by cases s <;> rfl

def freeInitialExponent : Ordinary → ℕ
  | .empty => 0
  | .single | .joined => 1
  | .separate => 2

def freeGet (r : Free.Row) : Ordinary → ℝ[X]
  | .empty => r.empty
  | .single => r.single
  | .separate => r.separate
  | .joined => r.joined

theorem free_initial_poly (s : Ordinary) :
    freeGet (Free.row 0) s = (X : ℝ[X]) ^ freeInitialExponent s := by
  cases s <;> simp [freeGet, Free.row, freeInitialExponent]

theorem free_advance_poly (r : Free.Row) (s : Ordinary) :
    freeGet (Free.advance r) s =
      (ordinaries.map fun dst =>
        ((table s.kind dst.kind).map fun w =>
          (X : ℝ[X]) ^ w.2 * freeGet r dst).sum).sum := by
  cases s <;> simp [ordinaries, table, Ordinary.kind, freeGet, Free.advance] <;> ring

def freeInitialJ (a b : ℤ) : List Jet :=
  ordinaries.map fun s => jmonomial a b (freeInitialExponent s) (1,0,0)

def freeAdvanceJ (a b : ℤ) (u : List Jet) : List Jet :=
  ordinaries.map fun s => (ordinaries.map fun dst =>
    ((table s.kind dst.kind).map fun w =>
      jmonomial a b w.2 (getFour u dst)).sum).sum

def freeTableJ (a b : ℤ) : ℕ → List Jet
  | 0 => freeInitialJ a b
  | n + 1 => freeAdvanceJ a b (freeTableJ a b n)

theorem freeGet_rep (a b : ℤ) (hb : b ≠ 0) (n : ℕ) (s : Ordinary) :
    JetRep a b (jetScale b (n + 1)) (getFour (freeTableJ a b n) s)
      (freeGet (Free.row n) s) := by
  induction n generalizing s with
  | zero =>
    rw [freeTableJ, freeInitialJ, getFour_map, free_initial_poly, jetScale]
    simpa [jetScale] using jetRep_monomial hb (jetRep_one a b)
      (show freeInitialExponent s ≤ 2 by cases s <;> decide)
  | succ n ih =>
    rw [freeTableJ, freeAdvanceJ, getFour_map, Free.row, free_advance_poly, jetScale]
    apply jetRep_list_sum
    intro dst _
    apply jetRep_list_sum
    intro w hw
    apply jetRep_monomial hb (ih dst)
    exact step_closed_le (.before s) (.before dst) (by simpa [stepWeights, Stage.kind] using hw)

def readFreeJ (u : List Jet) : Jet := getFour u .empty + getFour u .joined

theorem readFreeJ_rep (a b : ℤ) (hb : b ≠ 0) (n : ℕ) :
    JetRep a b (jetScale b (n + 1)) (readFreeJ (freeTableJ a b n))
      (Free.poly (n + 1)) := by
  rw [Free.poly_row]
  exact jetRep_add (freeGet_rep a b hb n .empty) (freeGet_rep a b hb n .joined)

end LadderMark

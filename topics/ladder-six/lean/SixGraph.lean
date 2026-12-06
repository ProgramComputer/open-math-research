import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Six
abbrev Site := ℕ × Bool
abbrev Edge := Site × Site
abbrev Piece := Finset Edge
abbrev Packing := Finset Piece
def touches (e : Edge) (v : Site) : Prop := e.1 = v ∨ e.2 = v
def usesSite (a : Piece) (v : Site) : Prop := ∃ e ∈ a, touches e v
def meets (a b : Piece) : Prop := ∃ v, usesSite a v ∧ usesSite b v
inductive Connected : Piece → Prop
  | one (e : Edge) : Connected {e}
  | join {a b : Piece} : Connected a → Connected b → meets a b → Connected (a ∪ b)
def Valid (p : Packing) : Prop :=
  (∀ a ∈ p, Connected a) ∧ ∀ a ∈ p, ∀ b ∈ p, meets a b → a = b
def edges (p : Packing) : Piece := p.biUnion id
def Small (s : ℕ) (p : Packing) : Prop := ∀ a ∈ p, a.card ≤ s
def rung (n : ℕ) : Edge := ((n,false),(n,true))
def rail (n : ℕ) (r : Bool) : Edge := ((n,r),(n+1,r))
def grid : ℕ → Piece
  | 0 => ∅
  | 1 => {rung 0}
  | n+2 => insert (rung (n+1)) (insert (rail n true) (insert (rail n false) (grid (n+1))))
end Six

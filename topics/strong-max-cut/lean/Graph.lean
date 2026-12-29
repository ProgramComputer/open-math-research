import Deviation
import Mathlib.Data.Finset.Prod

noncomputable section
namespace CutGame
open Finset

inductive Part where
  | A | B | C | D | E | X | Y | Z
  deriving DecidableEq
open Part
abbrev Vertex := Part × ℕ
abbrev Paint := Vertex → Color

def size : Part → ℕ
  | A | C => 20
  | B => 6
  | D => 4
  | E => 5
  | X | Y | Z => 400

def parts : Finset Part := {A,B,C,D,E,X,Y,Z}
def group (g : Part) := (range (size g)).image fun i => (g,i)
def graph : Finset Vertex := parts.biUnion group

theorem in_group {g h : Part} {i : ℕ} : (g,i) ∈ group h ↔ g = h ∧ i < size h := by
  simp [group,eq_comm,and_comm]

@[simp] theorem valid {g : Part} {i : ℕ} : (g,i) ∈ graph ↔ i < size g := by
  have hg : g ∈ parts := by cases g <;> simp [parts]
  simp [graph,mem_biUnion,in_group,hg]

/-- Complete joins, the two partial joins, and the edges to initial
segments of Z. No edge lies within a part. -/
def link : Part → ℕ → Part → ℕ → Prop
  | A, _, B, _ | B, _, A, _
  | A, _, C, _ | C, _, A, _
  | A, _, D, _ | D, _, A, _
  | A, _, E, _ | E, _, A, _
  | B, _, C, _ | C, _, B, _
  | B, _, E, _ | E, _, B, _
  | D, _, E, _ | E, _, D, _
  | X, _, Y, _ | Y, _, X, _
  | X, _, Z, _ | Z, _, X, _
  | Y, _, Z, _ | Z, _, Y, _ => True
  | C, i, E, j | E, j, C, i => i % 5 = j
  | B, i, D, j | D, j, B, i => i % 2 = j % 2
  | A, _, Z, z | Z, z, A, _
  | C, _, Z, z | Z, z, C, _
  | E, _, Z, z | Z, z, E, _ => z < 50
  | B, _, Z, z | Z, z, B, _ => z < 19
  | D, _, Z, z | Z, z, D, _ => z < 1
  | _, _, _, _ => False

def edge (v w : Vertex) := link v.1 v.2 w.1 w.2

theorem irreflexive (v : Vertex) : ¬edge v v := by
  rcases v with ⟨g,i⟩
  cases g <;> simp [edge,link]

theorem symmetric (v w : Vertex) : edge v w ↔ edge w v := by
  rcases v with ⟨g,i⟩
  rcases w with ⟨h,j⟩
  cases g <;> cases h <;> rfl

abbrev cost := loss graph edge
abbrev Fixed := Stable graph edge

theorem best {s : Paint} (h : Fixed s) (g : Part) (i : ℕ) (hi : i < size g) (c : Color) :
    cost s (g,i) (s (g,i)) ≤ cost s (g,i) c :=
  h.nash irreflexive _ (valid.mpr hi) c

theorem sum_graph (f : Vertex → ℕ) :
    ∑ v ∈ graph, f v = ∑ g ∈ parts, ∑ i ∈ range (size g), f (g,i) := by
  have d : (parts : Set Part).PairwiseDisjoint group := by
    intro g _ h _ n
    apply disjoint_left.mpr
    rintro ⟨p,i⟩ u v
    exact n ((in_group.mp u).1.symm.trans (in_group.mp v).1)
  rw [graph,sum_biUnion d]
  refine sum_congr rfl fun g _ => ?_
  rw [group,sum_image]
  exact fun i _ j _ h => (Prod.mk.inj h).2

end CutGame
end

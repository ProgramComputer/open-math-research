import SixUnion

namespace Six
open scoped Classical
noncomputable section

def blocks (A : Piece) : Packing := (decompose A).choose
theorem blocks_valid (A : Piece) : Valid (blocks A) := (decompose A).choose_spec.1
theorem edges_blocks (A : Piece) : edges (blocks A) = A := (decompose A).choose_spec.2

def part (A : Piece) (x : Site) : Piece :=
  if h : ∃ a ∈ blocks A, usesSite a x then h.choose else ∅

def merged (A : Piece) (x y : Site) : Piece := insert (x,y) (part A x ∪ part A y)
def rest (A : Piece) (x y : Site) : Packing :=
  ((blocks A).erase (part A x)).erase (part A y)

theorem part_cases (A : Piece) (x : Site) :
    part A x = ∅ ∨ part A x ∈ blocks A ∧ usesSite (part A x) x := by
  unfold part
  split
  · rename_i h
    exact Or.inr h.choose_spec
  · exact Or.inl rfl

theorem part_eq {A : Piece} {x : Site} {a : Piece} (ha : a ∈ blocks A)
    (hx : usesSite a x) : part A x = a := by
  have h : ∃ b ∈ blocks A, usesSite b x := ⟨a, ha, hx⟩
  rw [part, dif_pos h]
  exact (blocks_valid A).2 _ h.choose_spec.1 _ ha ⟨x,h.choose_spec.2,hx⟩

theorem block_subset {A a : Piece} (ha : a ∈ blocks A) : a ⊆ A := by
  intro e he
  rw [← edges_blocks A]
  exact mem_edges.mpr ⟨a,ha,he⟩

theorem part_subset (A : Piece) (x : Site) : part A x ⊆ A := by
  rcases part_cases A x with h|h
  · rw [h]; exact Finset.empty_subset _
  · exact block_subset h.1

theorem part_mem {A : Piece} {x : Site} (h : part A x ≠ ∅) : part A x ∈ blocks A :=
  ((part_cases A x).resolve_left h).1

theorem part_uses {A : Piece} {x : Site} (h : part A x ≠ ∅) : usesSite (part A x) x :=
  ((part_cases A x).resolve_left h).2

theorem empty_not_mem (A : Piece) : ∅ ∉ blocks A := by
  intro h
  simpa using ((blocks_valid A).1 _ h).nonempty

theorem mem_rest {A a : Piece} {x y : Site} :
    a ∈ rest A x y ↔ a ≠ part A y ∧ a ≠ part A x ∧ a ∈ blocks A := by
  simp only [rest, Finset.mem_erase]

end
end Six

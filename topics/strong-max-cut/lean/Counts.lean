import Graph

noncomputable section
namespace CutGame
open Part Finset
open scoped Classical

def num (s : Paint) (g : Part) (c : Color) : ℕ :=
  ∑ i ∈ range (size g), if s (g,i) = c then 1 else 0

def someNum (s : Paint) (g : Part) (c : Color) (f : ℕ → Prop) : ℕ :=
  ∑ i ∈ range (size g), if f i ∧ s (g,i) = c then 1 else 0

def Mono (s : Paint) (g : Part) (x : Color) : Prop :=
  ∀ i, i < size g → s (g,i) = x

def Uses (s : Paint) (g : Part) (x : Color) : Prop :=
  ∃ i, i < size g ∧ s (g,i) = x

theorem num_bound (s : Paint) (g : Part) (c : Color) : num s g c ≤ size g := by
  calc
    num s g c ≤ ∑ _ ∈ range (size g), 1 := sum_le_sum fun i _ => by split <;> omega
    _ = _ := by simp

theorem part_bound (s : Paint) (g : Part) (c : Color) (f : ℕ → Prop) :
    someNum s g c f ≤ num s g c := by
  unfold someNum num
  refine sum_le_sum fun i _ => ?_
  by_cases h : s (g,i) = c
  · by_cases z : f i <;> simp [h,z]
  simp [h]

theorem uses_iff {s : Paint} {g : Part} {x : Color} : Uses s g x ↔ 0 < num s g x := by
  have b : num s g x = ((range (size g)).filter fun i => s (g,i) = x).card := by
    simp [num]
  rw [b,card_pos]
  simp [Uses,Finset.Nonempty]

theorem mono_num {s : Paint} {g : Part} {x : Color} (m : Mono s g x) (c : Color) :
    num s g c = if x = c then size g else 0 := by
  calc
    num s g c = ∑ _ ∈ range (size g), if x = c then 1 else 0 :=
      sum_congr rfl fun i hi => by rw [m i (mem_range.mp hi)]
    _ = _ := by by_cases h : x = c <;> simp [h]

structure Three (x y z : Color) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

variable {x y z : Color}

theorem Three.all (d : Three x y z) (a : Color) : a = x ∨ a = y ∨ a = z := by
  rcases d with ⟨b,c,e⟩
  cases x <;> cases y <;> cases z <;> cases a <;> simp_all

theorem Three.swap (d : Three x y z) : Three y x z := ⟨Ne.symm d.xy,d.yz,d.xz⟩

theorem third (h : x ≠ y) : ∃ z, Three x y z := by
  cases x <;> cases y
  · contradiction
  · exact ⟨.blue,by constructor <;> decide⟩
  · exact ⟨.green,by constructor <;> decide⟩
  · exact ⟨.blue,by constructor <;> decide⟩
  · contradiction
  · exact ⟨.red,by constructor <;> decide⟩
  · exact ⟨.green,by constructor <;> decide⟩
  · exact ⟨.red,by constructor <;> decide⟩
  · contradiction

theorem totals (d : Three x y z) (s : Paint) (g : Part) :
    num s g x + num s g y + num s g z = size g := by
  unfold num
  rw [← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ range (size g), (1 : ℕ) := by
      apply sum_congr rfl
      intro i _
      rcases d.all (s (g,i)) with h|h|h <;>
        simp [h,d.xy,d.xz,d.yz,Ne.symm d.xy,Ne.symm d.xz,Ne.symm d.yz]
    _ = _ := by simp

end CutGame
end

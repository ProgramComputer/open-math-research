import Counts

noncomputable section
namespace CutGame
open Part Finset
open scoped Classical

theorem by_parts (f : Part → ℕ) :
    ∑ g ∈ parts, f g = f A + (f B + (f C + (f D + (f E + (f X + (f Y + f Z)))))) := by
  simp [parts]

theorem bill (s : Paint) (g : Part) (i : ℕ) (x : Color) :
    cost s (g,i) x = ∑ a ∈ parts, someNum s a x (link g i a) :=
  sum_graph _

theorem full_count (s : Paint) (g : Part) (x : Color) :
    someNum s g x (fun _ => True) = num s g x := by
  simp [someNum,num]

theorem no_count (s : Paint) (g : Part) (x : Color) :
    someNum s g x (fun _ => False) = 0 := by
  simp [someNum]

end CutGame
end

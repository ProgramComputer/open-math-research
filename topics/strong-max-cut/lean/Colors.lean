import Pin

noncomputable section
namespace CutGame
open Part Finset
open scoped Classical

variable {s : Paint} {x y z : Color}

theorem quiet (s : Paint) (g : Part) (x : Color) (i : ℕ) (hi : i < size g)
    (v : num s g x = 0) : s (g,i) ≠ x := by
  intro e
  have f : 0 < num s g x := uses_iff.mp ⟨i,hi,e⟩
  omega

theorem away (h : Fixed s) (m : Mono s Z z) (r : x ≠ z) :
    num s A z = 0 ∧ num s C z = 0 ∧ num s E z = 0 := by
  have u : ∀ i, cost s (A,i) x < cost s (A,i) z := by
    intro i
    rw [billA,billA,pin m _ 50 (by decide),pin m _ 50 (by decide)]
    simp [Ne.symm r]
    have b := num_bound s B x
    have c := num_bound s C x
    have d := num_bound s D x
    have e := num_bound s E x
    simp only [size] at b c d e
    omega
  have v : ∀ i, cost s (C,i) x < cost s (C,i) z := by
    intro i
    rw [billC,billC,pin m _ 50 (by decide),pin m _ 50 (by decide)]
    simp [Ne.symm r]
    have a := num_bound s A x
    have b := num_bound s B x
    have e := local_bound s E x (fun j => i % 5 = j)
    rw [c_to_e] at e
    simp only [size] at a b
    omega
  have w : ∀ i, i < size E → cost s (E,i) x < cost s (E,i) z := by
    intro i hi
    rw [billE,billE,pin m _ 50 (by decide),pin m _ 50 (by decide)]
    simp [Ne.symm r]
    have a := num_bound s A x
    have b := num_bound s B x
    have c := local_bound s C x (fun j => j % 5 = i)
    have d := num_bound s D x
    rw [e_to_c i hi] at c
    simp only [size] at a b d
    omega
  have q : ∀ g, (∀ i, i < size g → cost s (g,i) x < cost s (g,i) z) → num s g z = 0 := by
    intro g t
    by_contra n
    obtain ⟨i,hi,e⟩ := uses_iff.mpr (Nat.pos_of_ne_zero n)
    have f := best h g i hi x
    rw [e] at f
    exact (t i hi).not_ge f
  exact ⟨q A (fun i _ => u i),q C (fun i _ => v i),q E w⟩

theorem choose_majority (h : Fixed s) (m : Mono s Z z) :
    ∃ x y, Three x y z ∧ 10 ≤ num s A x := by
  obtain ⟨x,y,d⟩ : ∃ x y, Three x y z := by
    cases z
    · exact ⟨.green,.blue,by constructor <;> decide⟩
    · exact ⟨.blue,.red,by constructor <;> decide⟩
    · exact ⟨.red,.green,by constructor <;> decide⟩
  have a := (away h m d.xz).1
  have t := totals d s A
  rw [size] at t
  by_cases b : 10 ≤ num s A x
  · exact ⟨x,y,d,b⟩
  exact ⟨y,x,d.swap,by omega⟩

theorem opposite (h : Fixed s) (m : Mono s Z z) (d : Three x y z)
    (a : 0 < num s A x) : 0 < num s C y := by
  obtain ⟨i,hi,e⟩ := uses_iff.mpr a
  have f := best h A i hi y
  rw [e,billA,billA,pin m _ 50 (by decide),pin m _ 50 (by decide)] at f
  simp [Ne.symm d.yz,Ne.symm d.xz] at f
  have b := num_bound s B y
  have v := num_bound s D y
  have u := num_bound s E y
  have w := (away h m d.xz).2.1
  have t := totals d s C
  simp only [size] at b v u t
  omega

end CutGame
end

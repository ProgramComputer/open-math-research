import Totals

noncomputable section
namespace CutGame
open Part Finset
open scoped Classical

def tick (p : Prop) : ℕ := if p then 1 else 0

theorem full_sum (s : Paint) (g : Part) (x : Color) :
    num s g x = ∑ i ∈ range (size g), tick (s (g,i) = x) := by
  refine sum_congr rfl fun i _ => ?_
  by_cases a : s (g,i) = x <;> simp [tick,a]

theorem some_sum (s : Paint) (g : Part) (x : Color) (f : ℕ → Prop) :
    someNum s g x f = ∑ i ∈ range (size g), tick (f i ∧ s (g,i) = x) := by
  refine sum_congr rfl fun i _ => ?_
  by_cases a : f i <;> by_cases b : s (g,i) = x <;> simp [tick,a,b]

theorem notick : tick False = 0 := by simp [tick]

theorem billX (s : Paint) (i : ℕ) (x : Color) :
    cost s (X,i) x =
      num s Y x +
      num s Z x := by
  rw [bill,by_parts]
  simp only [some_sum,full_sum,link,true_and,false_and,notick,sum_const_zero,zero_add]

theorem billY (s : Paint) (i : ℕ) (x : Color) :
    cost s (Y,i) x =
      num s X x +
      num s Z x := by
  rw [bill,by_parts]
  simp only [some_sum,full_sum,link,true_and,false_and,notick,sum_const_zero,zero_add]

theorem billZ (s : Paint) (i : ℕ) (x : Color) :
    cost s (Z,i) x =
      someNum s A x (fun _ => i < 50) +
      someNum s B x (fun _ => i < 19) +
      someNum s C x (fun _ => i < 50) +
      someNum s D x (fun _ => i < 1) +
      someNum s E x (fun _ => i < 50) +
      num s X x +
      num s Y x := by
  rw [bill,by_parts]
  simp only [some_sum,full_sum,link,true_and,false_and,notick,sum_const_zero,add_zero,add_assoc]

theorem billA (s : Paint) (i : ℕ) (x : Color) :
    cost s (A,i) x =
      num s B x +
      num s C x +
      num s D x +
      num s E x +
      someNum s Z x (fun j => j < 50) := by
  rw [bill,by_parts]
  simp only [some_sum,full_sum,link,true_and,false_and,notick,sum_const_zero,zero_add,add_assoc]

theorem billB (s : Paint) (i : ℕ) (x : Color) :
    cost s (B,i) x =
      num s A x +
      num s C x +
      someNum s D x (fun j => i % 2 = j % 2) +
      num s E x +
      someNum s Z x (fun j => j < 19) := by
  rw [bill,by_parts]
  simp only [some_sum,full_sum,link,true_and,false_and,notick,sum_const_zero,zero_add,add_assoc]

theorem billC (s : Paint) (i : ℕ) (x : Color) :
    cost s (C,i) x =
      num s A x +
      num s B x +
      someNum s E x (fun j => i % 5 = j) +
      someNum s Z x (fun j => j < 50) := by
  rw [bill,by_parts]
  simp only [some_sum,full_sum,link,true_and,false_and,notick,sum_const_zero,zero_add,add_assoc]

theorem billD (s : Paint) (i : ℕ) (x : Color) :
    cost s (D,i) x =
      num s A x +
      someNum s B x (fun j => j % 2 = i % 2) +
      num s E x +
      someNum s Z x (fun j => j < 1) := by
  rw [bill,by_parts]
  simp only [some_sum,full_sum,link,true_and,false_and,notick,sum_const_zero,zero_add,add_assoc]

theorem billE (s : Paint) (i : ℕ) (x : Color) :
    cost s (E,i) x =
      num s A x +
      num s B x +
      someNum s C x (fun j => j % 5 = i) +
      num s D x +
      someNum s Z x (fun j => j < 50) := by
  rw [bill,by_parts]
  simp only [some_sum,full_sum,link,true_and,false_and,notick,sum_const_zero,zero_add,add_assoc]

end CutGame
end

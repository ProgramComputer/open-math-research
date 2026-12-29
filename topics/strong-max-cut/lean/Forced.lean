import Split

noncomputable section
namespace CutGame
open Part Finset
open scoped Classical

variable {s : Paint} {x y z : Color}

/-- A and C set the orientation. Comparing at most three prices
then forces E, D and B in that order. -/
theorem forceE (h : Fixed s) (m : Mono s Z z) (d : Three x y z)
    (a : Mono s A x) : Mono s E y := by
  intro i hi
  rcases d.all (s (E,i)) with e|e|e
  · have u := best h E i hi y
    rw [e,billE,billE,pin m _ 50 (by decide),pin m _ 50 (by decide)] at u
    simp [mono_num a,d.xy,Ne.symm d.xz,Ne.symm d.yz,size] at u
    have b := num_bound s B y
    have c := local_bound s C y (fun j => j % 5 = i)
    have w := num_bound s D y
    rw [e_to_c i hi] at c
    simp only [size] at b w
    omega
  · exact e
  exact (quiet s E z i hi (away h m d.xz).2.2 e).elim

theorem forceD (h : Fixed s) (m : Mono s Z z) (d : Three x y z)
    (a : Mono s A x) (e : Mono s E y) : Mono s D z := by
  intro i hi
  have u := best h D i hi z
  rw [billD,billD,pin m _ 1 (by decide),pin m _ 1 (by decide)] at u
  have b := local_bound s B z (fun j => j % 2 = i % 2)
  rw [d_to_b] at b
  rcases d.all (s (D,i)) with f|f|f
  · rw [f] at u
    simp [mono_num a,mono_num e,d.xz,d.yz,Ne.symm d.xy,Ne.symm d.xz,size] at u
    omega
  · rw [f] at u
    simp [mono_num a,mono_num e,d.xz,d.yz,d.xy,Ne.symm d.yz,size] at u
    omega
  exact f

theorem forceB (h : Fixed s) (m : Mono s Z z) (d : Three x y z)
    (a : Mono s A x) (c : Mono s C y) (e : Mono s E y) (f : Mono s D z) : Mono s B x := by
  intro i hi
  have u := best h B i hi x
  rw [billB,billB,pin m _ 19 (by decide),pin m _ 19 (by decide)] at u
  rcases d.all (s (B,i)) with v|v|v
  · exact v
  · rw [v] at u
    simp [mono_num a,mono_num c,mono_num e,f.selected,d.xy,Ne.symm d.xy,
      Ne.symm d.xz,Ne.symm d.yz,size] at u
  rw [v] at u
  simp [mono_num a,mono_num c,mono_num e,f.selected,b_to_d,d.xz,d.yz,Ne.symm d.xy,
    Ne.symm d.xz,size] at u

end CutGame
end

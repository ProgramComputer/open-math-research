import Obligation

noncomputable section
namespace CutGame
open Part Finset
open scoped Classical

variable {s : Paint}

def assign (s : Paint) (x y z : Color) : Paint
  | (X,_) => x
  | (Y,_) => y
  | (Z,_) => z
  | v => s v

/-- Assign every anchor to its prescribed color. Any changed anchor
strictly gains. Hence the whole assignment must already hold. -/
theorem anchors (h : Fixed s) : ∃ z, Mono s Z z := by
  obtain ⟨x,y,z,d,kx,ky,kz⟩ := assignment h
  let q := assign s x y z
  have mx : Mono q X x := fun _ _ => rfl
  have my : Mono q Y y := fun _ _ => rfl
  have mz : Mono q Z z := fun _ _ => rfl
  have gain : ∀ v ∈ graph, q v ≠ s v → cost q v (q v) < cost s v (s v) := by
    rintro ⟨g,i⟩ hi e
    have a : i < size g := valid.mp hi
    have b : 0 < num s g (s (g,i)) := uses_iff.mp ⟨i,a,rfl⟩
    cases g
    case X =>
      have ne : num s Y (s (X,i)) + num s Z (s (X,i)) ≠ 0 :=
        fun n => e (kx _ ⟨b,n⟩).symm
      rw [mx i a,billX,billX,mono_num my,mono_num mz]
      simp [Ne.symm d.xy,Ne.symm d.xz]
      omega
    case Y =>
      have ne : num s X (s (Y,i)) + num s Z (s (Y,i)) ≠ 0 :=
        fun n => e (ky _ ⟨b,n⟩).symm
      rw [my i a,billY,billY,mono_num mx,mono_num mz]
      simp [d.xy,Ne.symm d.yz]
      omega
    case Z =>
      have ne : ¬ num s X (s (Z,i)) + num s Y (s (Z,i)) ≤ 55 :=
        fun n => e (kz _ ⟨b,n⟩).symm
      rw [mz i a]
      have new := (core_bound q i z).2
      have old := (core_bound s i (s (Z,i))).1
      rw [mono_num mx,mono_num my] at new
      simp [d.xz,d.yz] at new
      omega
    all_goals exact (e rfl).elim
  exact ⟨z,fun i a => (h q gain _ (valid.mpr a)).symm⟩

end CutGame
end

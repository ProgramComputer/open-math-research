import Colors

noncomputable section
namespace CutGame
open Part Finset
open scoped Classical

variable {s : Paint} {x y z : Color}

/-- This alternate coalition removes all A-C conflicts. Settle both
classes at once, leaving every other player unchanged. -/
def separate (s : Paint) (x y : Color) : Paint
  | (A,_) => y
  | (C,_) => x
  | v => s v

theorem C_price (s : Paint) (m : Mono s Z z) (r : x ≠ z) (i : ℕ) :
    num s A x + num s B x ≤ cost s (C,i) x ∧
    cost s (C,i) x ≤ num s A x + num s B x + 1 := by
  rw [billC,pin m _ 50 (by decide)]
  have a := local_bound s E x (fun j => i % 5 = j)
  rw [c_to_e] at a
  simp [Ne.symm r]
  omega

theorem no_split (h : Fixed s) (m : Mono s Z z) (d : Three x y z)
    (major : 10 ≤ num s A x) : num s A y = 0 := by
  by_contra hy
  have ax : 0 < num s A x := by omega
  have ay : 0 < num s A y := by omega
  have cy := opposite h m d ax
  have cx := opposite h m d.swap ay
  obtain ⟨i,hi,ei⟩ := uses_iff.mpr ax
  obtain ⟨j,hj,ej⟩ := uses_iff.mpr ay
  obtain ⟨k,hk,ek⟩ := uses_iff.mpr cx
  have b := best h A j hj x
  rw [ej,billA,billA] at b
  have c := best h C k hk y
  rw [ek] at c
  have low := (C_price s m d.xz k).1
  have high := (C_price s m d.yz k).2
  let q := separate s x y
  have qa : Mono q A y := fun _ _ => rfl
  have qc : Mono q C x := fun _ _ => rfl
  have qz : Mono q Z z := fun _ t => m _ t
  have gain : ∀ v ∈ graph, q v ≠ s v → cost q v (q v) < cost s v (s v) := by
    rintro ⟨g,t⟩ ht ne
    have u : t < size g := valid.mp ht
    cases g
    case A =>
      have e : s (A,t) = x := by
        rcases d.all (s (A,t)) with e|e|e
        · exact e
        · exact (ne e.symm).elim
        · exact (quiet s A z t u (away h m d.xz).1 e).elim
      rw [qa _ u,e,billA,billA,mono_num qc]
      have qb : num q B y = num s B y := rfl
      have qd : num q D y = num s D y := rfl
      have qe : num q E y = num s E y := rfl
      have pin' : someNum q Z y (fun j => j < 50) = someNum s Z y (fun j => j < 50) := rfl
      rw [qb,qd,qe,pin']
      simp [d.xy]
      omega
    case C =>
      have e : s (C,t) = y := by
        rcases d.all (s (C,t)) with e|e|e
        · exact (ne e.symm).elim
        · exact e
        · exact (quiet s C z t u (away h m d.xz).2.1 e).elim
      rw [qc _ u,e]
      have new := (C_price q qz d.xz t).2
      have old := (C_price s m d.yz t).1
      rw [mono_num qa] at new
      simp [Ne.symm d.xy] at new
      have bound := num_bound q B x
      rw [size] at bound
      omega
    all_goals exact (ne rfl).elim
  have r := h q gain (A,i) (valid.mpr hi)
  exact d.xy (ei.symm.trans (r.symm.trans (qa i hi)))

theorem two (h : Fixed s) (m : Mono s Z z) (d : Three x y z)
    (major : 10 ≤ num s A x) : Mono s A x ∧ Mono s C y := by
  obtain ⟨u,v,_⟩ := away h m d.xz
  have no := no_split h m d major
  have a : Mono s A x := by
    intro i hi
    rcases d.all (s (A,i)) with e|e|e
    · exact e
    · exact (quiet s A y i hi no e).elim
    exact (quiet s A z i hi u e).elim
  refine ⟨a,?_⟩
  intro i hi
  rcases d.all (s (C,i)) with e|e|e
  · have low := (C_price s m d.xz i).1
    have high := (C_price s m d.yz i).2
    have b := best h C i hi y
    rw [e] at b
    have w := num_bound s B y
    rw [size] at w
    omega
  · exact e
  exact (quiet s C z i hi v e).elim

end CutGame
end

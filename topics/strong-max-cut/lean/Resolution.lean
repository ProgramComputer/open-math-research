import Forced

noncomputable section
namespace CutGame
open Part Finset
open scoped Classical

variable {s : Paint} {x y z : Color}

def switch (s : Paint) (x y z : Color) : Paint
  | (A,_) => y
  | (B,_) => z
  | (C,_) | (D,_) => x
  | v => s v

/-- A, B, C, D change together. Their respective conflicts fall from
6, 20, 1, 1 to 5, 19, 0, 0. All other vertices keep their colors. -/
theorem final_move (h : Fixed s) (m : Mono s Z z) (d : Three x y z)
    (a : Mono s A x) (c : Mono s C y) (e : Mono s E y)
    (f : Mono s D z) (b : Mono s B x) : False := by
  let q := switch s x y z
  have qa : Mono q A y := fun _ _ => rfl
  have qb : Mono q B z := fun _ _ => rfl
  have qc : Mono q C x := fun _ _ => rfl
  have qd : Mono q D x := fun _ _ => rfl
  have qe : Mono q E y := fun i hi => e i hi
  have qz : Mono q Z z := fun i hi => m i hi
  have gains : ∀ v ∈ graph, q v ≠ s v → cost q v (q v) < cost s v (s v) := by
    rintro ⟨g,i⟩ hi ne
    have t : i < size g := valid.mp hi
    cases g
    case A =>
      rw [qa i t,a i t,billA,billA,pin qz _ 50 (by decide),pin m _ 50 (by decide)]
      simp [mono_num qb,mono_num qc,mono_num qd,mono_num qe,mono_num b,mono_num c,
        mono_num f,mono_num e,d.xy,Ne.symm d.xy,Ne.symm d.xz,Ne.symm d.yz,size]
    case B =>
      rw [qb i t,b i t,billB,billB,pin qz _ 19 (by decide),pin m _ 19 (by decide)]
      simp [mono_num qa,mono_num qc,mono_num qe,mono_num a,mono_num c,mono_num e,
        qd.selected,f.selected,d.xz,d.yz,Ne.symm d.xy,Ne.symm d.xz,size]
    case C =>
      rw [qc i t,c i t,billC,billC,pin qz _ 50 (by decide),pin m _ 50 (by decide)]
      simp [mono_num qa,mono_num qb,mono_num a,mono_num b,qe.selected,e.selected,c_to_e,
        d.xy,Ne.symm d.xy,Ne.symm d.xz,Ne.symm d.yz]
    case D =>
      rw [qd i t,f i t,billD,billD,pin qz _ 1 (by decide),pin m _ 1 (by decide)]
      simp [mono_num qa,mono_num qe,mono_num a,mono_num e,qb.selected,b.selected,
        d.xz,d.yz,Ne.symm d.xy,Ne.symm d.xz]
    all_goals exact (ne rfl).elim
  have eq := h q gains (A,0) (valid.mpr (by decide))
  exact d.xy ((a 0 (by decide)).symm.trans (eq.symm.trans (qa 0 (by decide))))

theorem impossible (s : Paint) : ¬Fixed s := by
  intro h
  obtain ⟨z,m⟩ := anchors h
  obtain ⟨x,y,d,n⟩ := choose_majority h m
  obtain ⟨a,c⟩ := two h m d n
  have e := forceE h m d a
  have f := forceD h m d a e
  have b := forceB h m d a c e f
  exact final_move h m d a c e f b

theorem order_graph : graph.card = 1255 := by
  have ones : ∀ {α : Type} (t : Finset α), ∑ _ ∈ t, (1 : ℕ) = t.card := by
    intro α t
    simp
  have h := sum_graph (fun _ => 1)
  have b := by_parts size
  simp only [ones,card_range] at h
  exact h.trans b

theorem connected :
    ∃ hub ∈ graph, ∀ v ∈ graph, edge v hub ∨ ∃ w ∈ graph, edge v w ∧ edge w hub := by
  refine ⟨(Z,0),valid.mpr (by decide),?_⟩
  rintro ⟨g,i⟩ _
  cases g
  case Z => exact Or.inr ⟨(X,0),valid.mpr (by decide),trivial,trivial⟩
  all_goals left; simp [edge,link]

theorem resolution : Claim :=
  ⟨Vertex,graph,edge,order_graph,connected,irreflexive,symmetric,
    fun p => deviation (impossible p)⟩

#print axioms resolution


end CutGame
end

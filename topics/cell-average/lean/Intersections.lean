import Sylvester
import NodeDet
import Reduction

noncomputable section
namespace CellAverage

theorem mono_degree {n : ℕ} {z : Index} (hz : z ∈ basis n) :
    Degree n (fun w => w z.1 z.2) := by
  simpa only [one_mul,add_zero] using
    (Degree.step z.1 z.2 1 ((mem_basis _ _).mp hz) Degree.zero)


variable {n : ℕ} {u a : ℝ}

theorem shift_ann {p : Poly}
    (ann : ∀ v, Degree n v → residual u a (product p v) = 0) {z : Index}
    (hz : z ∈ basis n) : residual u a (shiftBy p z) = 0 := by
  have e : shiftBy p z = product p (fun w => w z.1 z.2) := rfl
  rw [e]
  exact ann _ (mono_degree hz)

theorem Intersection.ann (h : Intersection n u a) (i : Index ⊕ Index)
    (hi : i ∈ constraints n) : residual u a (rows h.q h.b i) = 0 := by
  rcases Finset.mem_disjSum.mp hi with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
  · change residual u a (shiftBy h.q z) = 0
    exact shift_ann h.annQ hz
  change residual u a (shiftBy h.b z) = 0
  exact shift_ann h.annB hz

theorem Intersection.rule (h : Intersection n u a) : HasRule n u := by
  let g i := detPoly h.q h.b (h.x i) (h.y i)
  have diag (l : ℕ) (hl : l < n*(n+1)) : val (g l) (h.x l) (h.y l) ≠ 0 := by
    unfold g
    rw [det_self h.degreeQ h.degreeB]
    exact h.simple l hl
  have weights (l : ℕ) (hl : l < n*(n+1)) : 0 ≤ cardinalWeight u a h.x h.y g l := by
    unfold cardinalWeight g
    rw [det_self h.degreeQ h.degreeB]
    exact h.sign l hl
  refine ⟨a,⟨⟨n*(n+1),h.x,h.y,cardinalWeight u a h.x h.y g,h.xCell,h.yCell,
    weights,?_⟩⟩,h.q,h.degreeQ,h.corner,h.annQ _ h.degreeQ⟩
  intro i j d
  exact cardinal_moments (constraints_dim h.positive)
    (constraints_degree h.degreeQ h.degreeB h.positive)
    (h.regular.independent h.positive h.degreeQ h.degreeB) h.ann
    (fun z _ l hl => constraints_zero h.degreeQ h.degreeB (h.zerosQ l hl) (h.zerosB l hl) z)
    (fun l _ => det_degree h.degreeQ h.degreeB (h.x l) (h.y l)) diag
    (fun l hl m hm ne => det_vanish h.degreeQ h.degreeB (h.zerosQ l hl) (h.zerosB l hl)
      (h.zerosQ m hm) (h.zerosB m hm) (h.distinct l hl m hm ne)) (2*i) (2*j) (by omega)

/-- The implication checks a family of certificates for a fixed degree.
No common choice of nodes at different parameter values is assumed. -/
theorem via_intersections : IntersectionTest := by
  intro k cert
  apply reduction
  intro t lo hi
  obtain ⟨a,⟨data⟩⟩ := cert t lo hi
  exact data.rule

#print axioms Intersection.rule
#print axioms via_intersections
end CellAverage

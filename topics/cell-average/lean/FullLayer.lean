import SimpleRows
import Lead

noncomputable section
namespace CellAverage
open Finset

variable {n : ℕ} {q b : Poly} {x y : ℕ → ℝ}

/-- Test an arbitrary functional on just the last homogeneous layer.
All determinant rows vanish on it for degree reasons. -/
theorem SimpleNodes.top_kernel (d : SimpleNodes n q b x y)
    (v : ℕ → ℝ) (ev : ∀ i ∈ positions n, topRows q b n i v = 0) :
    ∀ i < 2*n+1, v i = 0 := by
  let f j := detPoly q b (x j) (y j)
  let g := joinRows (rows q b) f
  let s := (constraints n).disjSum (range (n*(n+1)))
  have rank : Independent s g := by
    apply independent_join (x:=x) (y:=y) d.independent
    · exact fun i _ l hl => constraints_zero d.degreeQ d.degreeB (d.zerosQ l hl) (d.zerosB l hl) i
    · exact fun i hi => by unfold f;rw [det_self d.degreeQ d.degreeB];exact d.simple i hi
    · exact fun i hi j hj e => det_vanish d.degreeQ d.degreeB (d.zerosQ i hi) (d.zerosB i hi)
        (d.zerosQ j hj) (d.zerosB j hj) (d.distinct i hi j hj e)
  have deg (i) (hi : i ∈ s) : Degree (2*n) (g i) := by
    rcases mem_disjSum.mp hi with ⟨z,hz,rfl⟩ | ⟨j,_,rfl⟩
    · exact constraints_degree d.degreeQ d.degreeB d.positive _ hz
    · exact det_degree d.degreeQ d.degreeB (x j) (y j)
  have hn := d.positive
  have h (i) (hi : i ∈ s) : g i (scan (2*n) v) = 0 := by
    rcases mem_disjSum.mp hi with ⟨z,hz,rfl⟩ | ⟨j,_,rfl⟩
    · change rows q b z (scan (2*n) v) = 0
      by_cases he : level n z = 2*n
      · rw [← he,scan_level]
        exact ev _ (position_mem hn hz)
      have lt : level n z < 2*n := by
        rcases mem_disjSum.mp hz with ⟨w,hw,rfl⟩|⟨w,hw,rfl⟩ <;>
          have := (mem_basis _ _).mp hw <;> simp [level] at he ⊢ <;> omega
      exact (row_level d.degreeQ d.degreeB z).vanish _
        (fun u v h => ite_eq_right (show u+v ≠ 2*n by omega))
    · change detPoly q b (x j) (y j) (scan (2*n) v) = 0
      have eq : ∀ i j, i+j ≤ 2*n-1 → scan (2*n) v i j = 0 :=
        fun u w _ => ite_eq_right (show u+w ≠ 2*n by omega)
      exact sub_eq_zero.mpr ((((d.degreeQ.dx _).product (d.degreeB.dy _ _)).mono
        (show n-1+(n+1-1) ≤ 2*n-1 by omega)).vanish _ eq |>.trans
        ((((d.degreeB.dx _).product (d.degreeQ.dy _ _)).mono
          (show n+1-1+(n-1) ≤ 2*n-1 by omega)).vanish _ eq).symm)
  have card : s.card = (basis (2*n)).card := by
    unfold s
    rw [card_disjSum,card_range,constraints_dim hn]
  intro i hi
  have e : i+(2*n-i) = 2*n := by omega
  have a := vanishing_functional card deg rank _ h ⟨i,2*n-i⟩ ((mem_basis _ _).mpr e.le)
  simpa only [scan,e,ite_eq_left_iff,ite_true] using a

end CellAverage

import SimpleData
import FirstJet
import ShiftFree
import SplitRank

noncomputable section
namespace CellAverage.SimpleNodes
open Finset

variable {n : ℕ} {q b : Poly} {x y : ℕ → ℝ}
  (d : SimpleNodes n q b x y)
include d

theorem nonzero : q ≠ fun _ => 0 := by
  have h := d.simple 0 (Nat.mul_pos d.positive (Nat.succ_pos _))
  intro e
  apply h
  simp [e,jac,partialX,partialY]

theorem lower (c : Index → ℝ)
    (dep : ∀ i < n*(n+1), ∑ z ∈ basis (n-1), c z * (x i ^ z.1 * y i ^ z.2) = 0) :
    ∀ j ∈ basis (n-1), c j = 0 := by
  exact lower_rank (x:=x) (y:=y) d.positive (joint_det d.degreeQ d.degreeB d.positive)
    (det_degree d.degreeQ d.degreeB)
    (fun i hi => by rw [det_self d.degreeQ d.degreeB]; exact d.simple i hi)
    (fun i hi j hj e => det_vanish d.degreeQ d.degreeB (d.zerosQ i hi) (d.zerosB i hi)
      (d.zerosQ j hj) (d.zerosB j hj) (d.distinct i hi j hj e)) c dep

theorem independent : Independent (constraints n) (rows q b) := by
  intro a h
  have dep (w : Table) :
      (∑ z ∈ basis n, a (.inl z) * shiftBy q z w) +
      (∑ z ∈ basis (n-1), a (.inr z) * shiftBy b z w) = 0 := by
    simpa only [constraints,rows,sum_disjSum,Sum.elim_inl,Sum.elim_inr] using h w
  have vanish : ∀ j ∈ basis (n-1), a (.inr j) = 0 := by
    apply d.lower (fun j => a (.inr j))
    intro i hi
    have e := dep (jet q (x i) (y i))
    have zz : jac q q (x i) (y i) = 0 := by unfold jac;ring
    simp only [shift_jet q d.degreeQ (d.zerosQ i hi),shift_jet q d.degreeB (d.zerosB i hi),
      zz,zero_mul,mul_zero,sum_const_zero,zero_add] at e
    apply (mul_eq_zero.mp (show jac q b (x i) (y i) *
        (∑ z ∈ basis (n-1), a (.inr z) * (x i ^ z.1 * y i ^ z.2)) = 0 from ?_)).resolve_left
      (d.simple i hi)
    rw [mul_sum,← e]
    apply sum_congr rfl
    intro _ _
    ring
  intro i hi
  rcases mem_disjSum.mp hi with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · apply shifts_free d.degreeQ d.nonzero (fun j => a (.inl j)) _ j hj
    intro w
    have e := dep w
    rw [sum_eq_zero (fun z hz => mul_eq_zero_of_left (vanish z hz) _),add_zero] at e
    exact e
  exact vanish j hj

end CellAverage.SimpleNodes

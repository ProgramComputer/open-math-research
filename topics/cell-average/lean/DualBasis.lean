import SpanTest
import Cubature

noncomputable section
namespace CellAverage
open Finset

variable {I : Type} {s : Finset I} {f : I → Poly} {k n r : ℕ} {x y : ℕ → ℝ}

def joinRows (f : I → Poly) (g : ℕ → Poly) : I ⊕ ℕ → Poly := Sum.elim f g

/-- Complete independent constraints by adding polynomials whose
evaluations on the nodes form a diagonal matrix. -/
theorem independent_join {g : ℕ → Poly} (b : Independent s f)
    (zeros : ∀ i ∈ s, ∀ l < r, val (f i) (x l) (y l) = 0)
    (diag : ∀ l < r, val (g l) (x l) (y l) ≠ 0)
    (offdiag : ∀ i < r, ∀ l < r, i ≠ l → val (g i) (x l) (y l) = 0) :
    Independent (s.disjSum (range r)) (joinRows f g) := by
  intro u h
  have z (l : ℕ) (hl : l < r) : u (.inr l) = 0 := by
    have a := h (fun i j => x l^i * y l^j)
    rw [sum_disjSum] at a
    have c : ∑ i ∈ s, u (.inl i) * val (f i) (x l) (y l) = 0 :=
      sum_eq_zero (fun i hi => by rw [zeros i hi l hl,mul_zero])
    change (∑ i ∈ s, u (.inl i) * val (f i) (x l) (y l)) +
      (∑ i ∈ range r, u (.inr i) * val (g i) (x l) (y l)) = 0 at a
    rw [c,zero_add,sum_eq_single_of_mem l (mem_range.mpr hl)] at a
    · exact (mul_eq_zero.mp a).resolve_right (diag l hl)
    · intro i hi ne
      rw [offdiag i (mem_range.mp hi) l hl ne,mul_zero]
  intro i hi
  rcases mem_disjSum.mp hi with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · apply b (fun i => u (.inl i)) _ j hj
    intro w
    have a := h w
    rw [sum_disjSum] at a
    have c : ∑ i ∈ range r, u (.inr i) * joinRows f g (.inr i) w = 0 :=
      sum_eq_zero (fun i hi => by rw [z i (mem_range.mp hi),zero_mul])
    rw [c,add_zero] at a
    exact a
  exact z j (mem_range.mp hj)

def defect (θ a : ℝ) (r : ℕ) (x y w : ℕ → ℝ) : Table :=
  fun i j => mono θ a i j - ∑ l ∈ range r, w l * (x l ^ i * y l ^ j)

theorem Degree.defect {p : Poly} (d : Degree k p) (θ a : ℝ) (r : ℕ) (x y w : ℕ → ℝ) :
    p (CellAverage.defect θ a r x y w) =
      CellAverage.residual θ a p - ∑ l ∈ range r, w l * val p (x l) (y l) := by
  rw [d.residual]
  unfold val
  induction d with
  | zero => simp
  | step i j c _ _ ih =>
    dsimp only
    rw [ih]
    simp only [CellAverage.defect, mul_add (w _),sum_add_distrib]
    simp_rw [mul_left_comm (w _) c]
    rw [← mul_sum]
    ring

end CellAverage

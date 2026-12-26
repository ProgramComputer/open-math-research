import DualBasis

noncomputable section
namespace CellAverage
open Finset

variable {I : Type} {s : Finset I} {f : I → Poly} {n r : ℕ} {x y : ℕ → ℝ}
  {θ a : ℝ} {g : ℕ → Poly}

def cardinalWeight (θ a : ℝ) (x y : ℕ → ℝ) (g : ℕ → Poly) (i : ℕ) : ℝ :=
  residual θ a (g i) / val (g i) (x i) (y i)

/-- The rows in the ideal are killed by the residual and vanish at all the
nodes. One additional row per node completes a basis. Its residual divided
by its diagonal evaluation determines the weight at that node. -/
theorem cardinal_moments (dim : s.card + r = (basis (2*n)).card)
    (df : ∀ i ∈ s, Degree (2*n) (f i)) (b : Independent s f)
    (ann : ∀ i ∈ s, residual θ a (f i) = 0)
    (zeros : ∀ i ∈ s, ∀ l < r, val (f i) (x l) (y l) = 0)
    (dg : ∀ i < r, Degree (2*n) (g i))
    (diag : ∀ l < r, val (g l) (x l) (y l) ≠ 0)
    (offdiag : ∀ i < r, ∀ l < r, i ≠ l → val (g i) (x l) (y l) = 0)
    (i j : ℕ) (d : i + j ≤ 2*n) :
    mono θ a i j = ∑ l ∈ range r, cardinalWeight θ a x y g l * (x l ^ i * y l ^ j) := by
  let w := cardinalWeight θ a x y g
  have eq : (s.disjSum (range r)).card = (basis (2*n)).card := by
    rw [card_disjSum,card_range,dim]
  have bd : ∀ u ∈ s.disjSum (range r), Degree (2*n) (joinRows f g u) := by
    intro u hu
    rcases mem_disjSum.mp hu with ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩
    · exact df l hl
    exact dg l (mem_range.mp hl)
  have vk : ∀ u ∈ s.disjSum (range r), joinRows f g u (defect θ a r x y w) = 0 := by
    intro u hu
    rw [(bd u hu).defect]
    rcases mem_disjSum.mp hu with ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩
    · change residual θ a (f l) - (∑ z ∈ range r, w z * val (f l) (x z) (y z)) = 0
      rw [ann l hl, sum_eq_zero (fun z hz => by rw [zeros l hl z (mem_range.mp hz),mul_zero]),
        sub_self]
    change residual θ a (g l) - (∑ z ∈ range r, w z * val (g l) (x z) (y z)) = 0
    rw [sum_eq_single_of_mem l hl]
    · unfold w cardinalWeight
      rw [div_mul_cancel₀ _ (diag l (mem_range.mp hl)),sub_self]
    intro z hz ne
    rw [offdiag l (mem_range.mp hl) z (mem_range.mp hz) (Ne.symm ne),mul_zero]
  exact sub_eq_zero.mp (vanishing_functional eq bd (independent_join b zeros diag offdiag)
    _ vk ⟨i,j⟩ ((mem_basis _ _).mpr d))

end CellAverage

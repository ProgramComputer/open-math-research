import ProductSlices

/-!
A zero tensor norm would make every extracted y row zero. Pairing
against each coefficient in y then shows that the x rows all have
zero norm as well. Strict positivity leaves only the zero polynomial.
-/
noncomputable section
namespace CellAverage
open MomentTensor

theorem via_product_pos : ProductPosTest := by
  intro n μ β hx hy p d ne
  let K : Table := fun i j => μ (i+j)
  have h : Pos n K := by
    constructor
    · intro i j
      unfold K
      rw [Nat.add_comm]
    intro f df
    by_cases z : f = 0
    · rw [z]; exact le_rfl
    exact (hx _ df z).le
  change 0 < form K β p
  by_contra! fail
  have kill (k : ℕ) (hk : k ≤ n) : sliceY p (K k) = 0 := by
    by_contra nz
    have g := (h.drop_pos hk).form_nonneg hy d
    rw [form_drop K β k d] at g
    have nk : (fun w : ℕ → ℝ => w k) ≠ 0 := by
      intro e
      exact (one_ne_zero : (1:ℝ) ≠ 0) (congrFun e (fun _ => 1))
    have diag : 0 < K k k := hx _ (row_atom hk) nk
    exact (mul_pos (inv_pos.mpr diag) (hy _ (d.sliceY _) nz)).not_ge
      ((sub_nonneg.mp g).trans fail)
  apply ne
  apply d.coeff_zero
  intro i j _
  have f := d.sliceX (entry j)
  have z : sliceX p (entry j) = 0 := by
    by_contra nz
    apply (hx _ f nz).ne'
    apply f.vanish
    intro k hk
    exact congrFun (kill k hk) (entry j)
  exact congrFun z (entry i)

end CellAverage

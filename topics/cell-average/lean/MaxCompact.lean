import MaxRate
import MovingDet

/-!
Compactness for homogeneous quotients. Normalize by the sum of the
absolute values of the coefficients. Its continuity keeps a limiting
polynomial nonzero, without knowing a point where it does not vanish.
-/
noncomputable section
namespace CellAverage
open Finset

variable {n : ℕ} {p : Poly} {u a : ℝ}

structure UnitTable (n : ℕ) (A : Table) : Prop where
  total : mass n A = 1
  bounded : ∀ i j, i ≤ n → j ≤ n → |A i j| ≤ 1

theorem Degree.coeff_mass (d : Degree n p) (ne : p ≠ 0) :
    0 < mass n (coeff p) := by
  by_contra! h
  apply ne
  exact d.coeff_zero fun i j hij => abs_nonpos_iff.mp ((entry_le_mass i j hij).trans h)

theorem Degree.unit_table (d : Degree n p) (ne : p ≠ 0) :
    ∃ A c, UnitTable n A ∧ build n A = rescale p c := by
  let c := (mass n (coeff p))⁻¹
  let A : Table := fun i j => c * coeff p i j
  have b := d.coeff_mass ne
  have t : 0 < c := inv_pos.mpr b
  have h : mass n A = 1 := by
    have h' : mass n A = c * mass n (coeff p) := by
      simp only [mass,A,abs_mul,abs_of_pos t,mul_sum]
    exact h'.trans (inv_mul_cancel₀ b.ne')
  refine ⟨A,c,⟨h,?_⟩,?_⟩
  · intro i j _ _
    by_cases v : i+j ≤ n
    · exact (entry_le_mass i j v).trans_eq h
    have z : coeff p i j = 0 := by
      apply d.vanish
      intro r s a
      unfold entry
      split_ifs <;> first | omega | simp
    simp [A,z]
  · funext w
    unfold rescale
    rw [← d.expand w]
    simp only [build,A,mul_sum,mul_assoc]

theorem rescale_zero (d : Degree n p) (z : residual u a (square p) = 0) (c : ℝ) :
    residual u a (square (rescale p c)) = 0 := by
  obtain ⟨h,g⟩ := scale_values d c u
  unfold residual at z ⊢
  rw [h,g,mul_left_comm a,← mul_sub,z,mul_zero]

theorem unit_from_ratio (h : a ∈ ratios u (squares (2*n))) :
    ∃ A, UnitTable n A ∧ residual u a (square (build n A)) = 0 := by
  rcases h with ⟨_,⟨p,d,rfl⟩,ne,rfl⟩
  have np : p ≠ 0 := by
    intro z
    apply ne
    rw [z]
    simp [square,boundary,edgeX,edgeY]
  obtain ⟨A,c,t,e⟩ := (d.mono (show 2*n/2 ≤ n by omega)).unit_table np
  refine ⟨A,t,?_⟩
  rw [e]
  exact rescale_zero d (by rw [residual,div_mul_cancel₀ _ ne,sub_self]) c

theorem CloseTable.poly {A : ℕ → Table} {B : Table} (h : CloseTable n A B) :
    TendsPoly (fun i => build n (A i)) (build n B) :=
  fun w => Near.triangle (fun i j k => A i j k * w j k) (fun j k => B j k * w j k)
    (fun j k hj hk => (h j k hj hk).mul (Near.const _))

theorem unit_compact {A : ℕ → Table} (h : ∀ i, UnitTable n (A i)) :
    ∃ σ : ℕ → ℕ, (∀ i, i ≤ σ i) ∧ ∃ p,
      Degree n p ∧ p ≠ 0 ∧ TendsPoly (fun i => build n (A (σ i))) p := by
  obtain ⟨σ,B,hσ,hB⟩ := table_compact A n (fun i => (h i).bounded)
  have close : CloseTable n (fun i => A (σ i)) B := hB
  have m : mass n B = 1 := by
    have e := close.mass
    simp_rw [fun i => (h i).total] at e
    exact e.unique (Near.const 1)
  refine ⟨σ,hσ,build n B,build_degree n B,?_,close.poly⟩
  intro z
  have b := area_pos m
  rw [z] at b
  exact (lt_irrefl (0:ℝ)) b

end CellAverage

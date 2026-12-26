import Mass
import Cubature
noncomputable section
namespace CellAverage
open Finset

def rescale (p : Poly) (c : ℝ) : Poly := fun w => c * p w

theorem scale_square {p : Poly} {n : ℕ} (hp : Degree n p) (c : ℝ) (w : Table) :
    square (rescale p c) w = c^2 * square p w := by
  unfold square rescale
  rw [hp.scale c (fun i j => p (fun r s => w (i+r) (j+s)))]
  ring

theorem scale_values {p : Poly} {n : ℕ} (hp : Degree n p) (c θ : ℝ) :
    area (square (rescale p c)) = c^2 * area (square p) ∧
    boundary θ (square (rescale p c)) = c^2 * boundary θ (square p) := by
  unfold area boundary edgeX edgeY
  simp only [scale_square hp]
  exact ⟨trivial,by ring⟩

theorem norm_build {n : ℕ} {p : Poly} (hp : Degree n p) (e : val p 1 1 = 1) :
    ∃ (A : Table) (c : ℝ), mass n A = 1 ∧
      (∀ i j, i ≤ n → j ≤ n → |A i j| ≤ 1) ∧ build n A = rescale p c := by
  let c := (mass n (coeff p))⁻¹
  let A : Table := fun i j => c * coeff p i j
  have b := mass_pos hp e
  have t : 0 < c := inv_pos.mpr b
  have h : mass n A = 1 := by
    have h' : mass n A = c * mass n (coeff p) := by
      simp only [mass,A,abs_mul,abs_of_pos t,mul_sum]
    exact h'.trans (inv_mul_cancel₀ b.ne')
  refine ⟨A,c,h,?_,?_⟩
  · intro i j _ _
    by_cases d : i+j ≤ n
    · exact (entry_le_mass i j d).trans_eq h
    have z : coeff p i j = 0 := by
      apply hp.vanish
      intro r s a
      unfold entry
      split_ifs <;> first | omega | simp
    simp [A,z]
  · funext w
    unfold rescale
    rw [← hp.expand w]
    simp only [build,A,mul_sum,mul_assoc]

def Dominates (k : ℕ) (θ : ℝ) (q : Poly) : Prop :=
  ∀ p, positive k p → area (square q) * boundary θ p ≤ area p * boundary θ (square q)

theorem HasRule.dominate {k : ℕ} {u : ℝ} (r : HasRule (k/2) u)
    (l : -1 ≤ u) (g : u ≤ 1) :
    ∃ A : Table, mass (k/2) A = 1 ∧ (∀ i j, i ≤ k/2 → j ≤ k/2 → |A i j| ≤ 1) ∧
      Dominates k u (build (k/2) A) := by
  obtain ⟨b,⟨t⟩,q,dq,one,eq⟩ := r
  obtain ⟨A,c,m,h,e⟩ := norm_build dq one
  refine ⟨A,m,h,?_⟩
  rw [e]
  intro p hp
  obtain ⟨x,y⟩ := scale_values dq c u
  rw [x,y,sub_eq_zero.mp eq]
  have v := mul_le_mul_of_nonneg_right (sub_nonneg.mp (t.lower (by omega) p hp))
    (mul_nonneg (sq_nonneg c) (boundary_nonneg dq.positiveSquare l g))
  linarith only [v]

end CellAverage

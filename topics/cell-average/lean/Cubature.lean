import CellRule
/-! It suffices to check one triangle of even moments. Each node
stands for its full orbit under the two coordinate reflections. -/
noncomputable section
namespace CellAverage

namespace Cubature
variable {n k : ℕ} {θ a : ℝ} {p q : Poly}
variable (u : Cubature n θ a)

theorem moments (i j : ℕ) (d : i + j ≤ 2*n+1) :
    mono θ a i j = ∑ l ∈ Finset.range u.count,
      u.w l * (endPt i * endPt j * (u.x l ^ i * u.y l ^ j)) := by
  by_cases e : i % 2 = 0
  · by_cases f : j % 2 = 0
    · obtain ⟨r,rfl⟩ : ∃ r, i = 2*r := ⟨i/2,by omega⟩
      obtain ⟨s,rfl⟩ : ∃ s, j = 2*s := ⟨j/2,by omega⟩
      simpa only [endPt,ite_eq_left e,ite_eq_left f,one_mul] using
        u.evenMoments r s (by omega)
    · simp [mono,moment,endPt,f]
  · simp [mono,moment,endPt,e]

theorem integrate (hp : Degree k p) (d : k ≤ 2*n+1) :
    residual θ a p = ∑ l ∈ Finset.range u.count, u.w l * signs p (u.x l) (u.y l) := by
  rw [hp.residual]
  simp_rw [hp.signs_eq]
  induction hp with
  | zero => simp
  | step i j c d' _ ih =>
    dsimp only
    rw [u.moments i j (d'.trans d),ih,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem lower (u : Cubature n θ a) (d : k ≤ 2*n+1) (p : Poly) (hp : positive k p) :
    0 ≤ residual θ a p := by
  rw [u.integrate hp.1 d]
  apply Finset.sum_nonneg
  intro l hl
  have h := Finset.mem_range.mp hl
  exact mul_nonneg (u.pos l h) (signs_nonneg hp.2 (u.xCell l h) (u.yCell l h))

end Cubature
end CellAverage

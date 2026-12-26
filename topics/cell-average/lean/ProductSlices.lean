import ProductSchur
import MaxRate

noncomputable section
namespace CellAverage

def sliceX (p : Poly) (v : ℕ → ℝ) : RowFn := fun w => p (fun i j => w i * v j)
def sliceY (p : Poly) (v : ℕ → ℝ) : RowFn := fun w => p (fun i j => v i * w j)

variable {n : ℕ} {p : Poly}

theorem Degree.sliceX (d : Degree n p) (v : ℕ → ℝ) : RowDegree n (CellAverage.sliceX p v) := by
  induction d with
  | zero => exact Degree.zero
  | @step p i j a h _ ih =>
    have e (x : ℝ) : a * (x * v j) = (a * v j)*x := by ring
    change RowDegree n (fun w => a * (w i * v j) + CellAverage.sliceX p v w)
    simp only [e]
    exact ((row_atom (by omega : i ≤ n)).times (a*v j)).sum ih

theorem Degree.sliceY (d : Degree n p) (v : ℕ → ℝ) : RowDegree n (CellAverage.sliceY p v) := by
  induction d with
  | zero => exact Degree.zero
  | @step p i j a h _ ih =>
    change RowDegree n (fun w => a * (v i * w j) + CellAverage.sliceY p v w)
    simp only [← mul_assoc a (v i)]
    exact ((row_atom (by omega : j ≤ n)).times (a*v i)).sum ih

theorem Degree.sub (d : Degree n p) (w v : Table) :
    p (fun i j => w i j - v i j) = p w - p v := by
  induction d with
  | zero => exact (sub_zero _).symm
  | step i j a _ _ ih => dsimp only; rw [ih]; ring

namespace MomentTensor

def form (K : Table) (μ : ℕ → ℝ) (p : Poly) :=
  p (fun i j => p (fun r s => K i r * μ (j+s)))

variable {K : Table} {μ : ℕ → ℝ}

theorem form_drop (K : Table) (μ : ℕ → ℝ) (k : ℕ) (d : Degree n p) :
    form (drop K k) μ p = form K μ p -
      (K k k)⁻¹ * rowMul (sliceY p (K k)) (sliceY p (K k)) μ := by
  let A : Table := fun i j => p (fun r s => K i r * μ (j+s))
  let B : Table := fun i j => K k i * p (fun r s => K k r * μ (j+s))
  have e (i j : ℕ) : p (fun r s => drop K k i r * μ (j+s)) = A i j - (K k k)⁻¹*B i j := by
    unfold A B
    rw [← mul_assoc,← d.scale,← d.sub]
    congr 1
    funext r s
    unfold drop
    ring
  unfold form
  simp_rw [e]
  rw [d.sub A (fun i j => (K k k)⁻¹*B i j),d.scale _ B]
  rfl

theorem Pos.drop_le (h : Pos n K)
    (hy : ∀ g, RowDegree n g → g ≠ 0 → 0 < rowMul g g μ)
    (d : Degree n p) {k : ℕ} (hk : k ≤ n) : form (drop K k) μ p ≤ form K μ p := by
  rw [form_drop K μ k d]
  apply sub_le_self
  have diag : 0 ≤ K k k := h.nonneg _ (row_atom hk)
  apply mul_nonneg (inv_nonneg.mpr diag)
  by_cases z : sliceY p (K k) = 0
  · rw [z]; exact le_rfl
  exact (hy _ (d.sliceY _) z).le

theorem Pos.form_nonneg (h : Pos n K)
    (hy : ∀ g, RowDegree n g → g ≠ 0 → 0 < rowMul g g μ)
    (d : Degree n p) : 0 ≤ form K μ p := by
  suffices aux : ∀ m ≤ n+1, ∀ L : Table, Pos n L →
      (∀ i j, m ≤ i → i ≤ n → j ≤ n → L i j = 0) → 0 ≤ form L μ p from
    aux _ le_rfl K h (by intros; omega)
  intro m
  induction m with
  | zero =>
    intro _ L _ z
    have e : form L μ p = 0 := by
      unfold form
      apply d.vanish
      intro i j ij
      apply d.vanish
      intro r s rs
      rw [z i r (by omega) (by omega) (by omega),zero_mul]
    exact e.symm.le
  | succ m ih =>
    intro hm L hL z
    have e : m ≤ n := by omega
    apply le_trans _ (hL.drop_le hy d e)
    apply ih (by omega) _ (hL.drop_pos e)
    intro i j mi hin hjn
    rcases mi.eq_or_lt with rfl|lt
    · exact hL.drop_zero e hjn
    unfold drop
    rw [z i j lt hin hjn,hL.symm m i,z i m lt hin e,mul_zero,zero_mul,sub_zero]

end MomentTensor
end CellAverage

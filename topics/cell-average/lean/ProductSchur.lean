import BlockTest
import LegDegrees
import RowOrthogonal

/-!
Eliminate one coordinate of a positive semidefinite form at a time.
A zero diagonal entry already gives a zero row. At a positive pivot,
subtract the corresponding rank-one term by completing the square.
-/
noncomputable section
namespace CellAverage
namespace MomentTensor

def quad (K : Table) (f : RowFn) := f (fun i => f (K i))
structure Pos (n : ℕ) (K : Table) : Prop where
  symm : ∀ i j, K i j = K j i
  nonneg : ∀ f, RowDegree n f → 0 ≤ quad K f

def drop (K : Table) (k : ℕ) : Table :=
  fun i j => K i j - ((K k k)⁻¹*K k i)*K k j

variable {n k i : ℕ} {K : Table} {f : RowFn}

theorem Pos.shift (h : Pos n K) (hk : k ≤ n) (d : RowDegree n f) (t : ℝ) :
    0 ≤ quad K f + 2*t*f (K k) + t^2*K k k := by
  have u := h.nonneg _ (d.sum ((row_atom hk).times t))
  have e : (fun i => f (K i)+t*K i k) = (fun i => f (K i)+t*K k i) := by
    funext i
    rw [h.symm i k]
  unfold quad at u ⊢
  dsimp only at u
  rw [e,d.row.add (fun i => f (K i)) (fun i => t*K k i),d.row.scale t (K k)] at u
  linarith only [u]

theorem Pos.zero_row (h : Pos n K) (hk : k ≤ n) (z : K k k = 0)
    (hi : i ≤ n) : K k i = 0 := by
  by_contra ne
  let t := -(K i i+1)/(2*K k i)
  have g : t*(2*K k i) = -(K i i+1) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) ne)
  have w := h.shift hk (row_atom hi) t
  change 0 ≤ K i i + 2*t*K k i + t^2*K k k at w
  rw [z,mul_zero] at w
  linarith only [w,g]

theorem quad_drop (K : Table) (k : ℕ) (d : Row f) :
    quad (drop K k) f = quad K f - (K k k)⁻¹*(f (K k))^2 := by
  have e (i : ℕ) : f (drop K k i) = f (K i) - ((K k k)⁻¹*K k i)*f (K k) := by
    unfold drop
    rw [d.sub (K i) (fun j => ((K k k)⁻¹*K k i)*K k j),d.scale _ (K k)]
  unfold quad
  simp_rw [e,show ∀ i, (K k k)⁻¹*K k i*f (K k) = ((K k k)⁻¹*f (K k))*K k i by
    intro i; ring]
  rw [d.sub (fun i => f (K i)) (fun i => ((K k k)⁻¹*f (K k))*K k i),d.scale _ (K k)]
  ring

theorem Pos.drop_pos (h : Pos n K) (hk : k ≤ n) : Pos n (drop K k) := by
  constructor
  · intro i j
    unfold drop
    rw [h.symm i j]
    ring
  intro g d
  rw [quad_drop K k d.row]
  by_cases z : K k k = 0
  · simpa only [z,inv_zero,zero_mul,sub_zero] using h.nonneg g d
  have u := h.shift hk d (-g (K k) / K k k)
  refine u.trans_eq ?_
  field_simp
  ring

theorem Pos.drop_zero (h : Pos n K) (hk : k ≤ n) (hi : i ≤ n) :
    drop K k k i = 0 := by
  unfold drop
  by_cases z : K k k = 0
  · rw [h.zero_row hk z hi,mul_zero,sub_zero]
  rw [inv_mul_cancel₀ z,one_mul,sub_self]

end MomentTensor
end CellAverage

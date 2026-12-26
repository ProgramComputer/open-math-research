import SimpleRank
import Intersections
import MovingJac

noncomputable section
namespace CellAverage
open Finset
variable {n i : ℕ} {u a : ℝ}

def NodePath.data (g : NodePath n) (lo : 0 < u) (hi : u ≤ 1)
    {x y : ℕ → ℝ} (h : GoodNodes n u (g.a u) (g.q u) (g.b u) x y) :
    Intersection n u (g.a u) where
  q := g.q u
  b := g.b u
  x := x
  y := y
  positive := g.positive
  degreeQ := g.degreeQ _ lo hi
  degreeB := g.degreeB _ lo hi
  corner := g.corner _ lo hi
  annQ := g.annQ _ lo hi
  annB := g.annB _ lo hi
  regular := simple_rank n (g.q u) (g.b u) x y
    ⟨g.positive,g.degreeQ _ lo hi,g.degreeB _ lo hi,h.distinct,h.zerosQ,h.zerosB,h.simple⟩
  distinct := h.distinct
  xCell j hj := (h.xCell j hj).le
  yCell j hj := (h.yCell j hj).le
  zerosQ := h.zerosQ
  zerosB := h.zerosB
  simple := h.simple
  sign j hj := (sign_weight (h.signs j hj)).le

/-- The total residual mass controls every weight. As a result no
positive rule can approach a multiple node unless the integrated
determinant tends to zero there. -/
theorem Intersection.weight_bound (h : Intersection n u a) (ha : 0 ≤ a)
    (hi : i < n*(n+1)) :
    |residual u a (detPoly h.q h.b (h.x i) (h.y i))| ≤ |jac h.q h.b (h.x i) (h.y i)| := by
  let g j := detPoly h.q h.b (h.x j) (h.y j)
  let w := cardinalWeight u a h.x h.y g
  have diag (l : ℕ) (hl : l < n*(n+1)) : val (g l) (h.x l) (h.y l) ≠ 0 := by
    unfold g
    rw [det_self h.degreeQ h.degreeB]
    exact h.simple l hl
  have weights (l : ℕ) (hl : l < n*(n+1)) : 0 ≤ w l := by
    unfold w cardinalWeight g
    rw [det_self h.degreeQ h.degreeB]
    exact h.sign l hl
  have z := cardinal_moments (constraints_dim h.positive)
    (constraints_degree h.degreeQ h.degreeB h.positive)
    (h.regular.independent h.positive h.degreeQ h.degreeB) h.ann
    (fun z _ l hl => constraints_zero h.degreeQ h.degreeB (h.zerosQ l hl) (h.zerosB l hl) z)
    (fun l _ => det_degree h.degreeQ h.degreeB (h.x l) (h.y l)) diag
    (fun l hl m hm ne => det_vanish h.degreeQ h.degreeB (h.zerosQ l hl) (h.zerosB l hl)
      (h.zerosQ m hm) (h.zerosB m hm) (h.distinct l hl m hm ne)) 0 0 (by omega)
  have hz : ∑ j ∈ range (n*(n+1)), w j ≤ 1 := by
    simp only [pow_zero,mul_one] at z
    rw [← show mono u a 0 0 = ∑ j ∈ range (n*(n+1)), w j from z]
    norm_num [mono,moment,endPt]
    linarith
  have h1 : |w i| ≤ 1 := by
    rw [abs_of_nonneg (weights i hi)]
    exact (single_le_sum (f:=w) (fun l hl => weights l (mem_range.mp hl))
      (mem_range.mpr hi)).trans hz
  unfold w cardinalWeight g at h1
  rw [det_self h.degreeQ h.degreeB,abs_div] at h1
  exact (div_le_one (abs_pos.mpr (h.simple i hi))).mp h1

end CellAverage

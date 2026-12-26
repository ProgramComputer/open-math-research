import NearMoments
import Dominates
import DenseWeights

noncomputable section
namespace CellAverage
variable {k : ℕ} {A : ℕ → Table} {B : Table} {u : ℕ → ℝ} {θ : ℝ}

theorem boundary_near (e : Near u θ) {f g : ℕ → ℝ} {x y : ℝ}
    (v : Near f x) (w : Near g y) :
    Near (fun n => (1+u n) * f n + (1-u n) * g n) ((1+θ)*x+(1-θ)*y) :=
  (((Near.const 1).add e).mul v).add (((Near.const 1).sub e).mul w)

theorem close_dominates (e : Near u θ) (h : CloseTable (k/2) A B)
    (t : ∀ n, Dominates k (u n) (build (k/2) (A n))) :
    Dominates k θ (build (k/2) B) := by
  intro p hp
  have a := h.square (fun i j => moment i * moment j)
  have b := boundary_near e (Near.const (edgeX p)) (Near.const (edgeY p))
  have c := boundary_near e (h.square (fun i j => endPt i * moment j))
    (h.square (fun i j => moment i * endPt j))
  exact (a.mul b).le ((Near.const (area p)).mul c) (fun n => t n p hp)

theorem choose_rules (h : ApproxRules (k/2) θ) :
    ∃ u : ℕ → ℝ, Near u θ ∧ ∀ n, -1 ≤ u n ∧ u n ≤ 1 ∧ HasRule (k/2) (u n) := by
  choose u f using fun n : ℕ => h (1 / ((n:ℝ)+1)) (by positivity)
  refine ⟨u,?_,fun n => ⟨(f n).1,(f n).2.1,(f n).2.2.2⟩⟩
  intro ε he
  obtain ⟨N,t⟩ := exists_nat_gt (1/ε)
  refine ⟨N,?_⟩
  intro n hn
  apply (f n).2.2.1.trans
  have a : (N:ℝ) ≤ n := by exact_mod_cast hn
  apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  linarith only [mul_le_mul_of_nonneg_right a he.le,(div_lt_iff₀ he).mp t,he]

/-- A limiting optimizer can be extracted from the coefficients of the
saturating squares. The nodes and weights need not have a common index set. -/
theorem closed_rule (lo : -1 ≤ θ) (hi : θ ≤ 1)
    (h : ApproxRules (k/2) θ) : Claim k θ := by
  obtain ⟨u,e,f⟩ := choose_rules (k:=k) h
  choose A m b t using fun n =>
    HasRule.dominate (k:=k) (f n).2.2 (f n).1 (f n).2.1
  obtain ⟨σ,B,v,r⟩ := table_compact A (k/2) b
  have g : CloseTable (k/2) (fun n => A (σ n)) B := r
  have z := close_dominates (k:=k) (e.comp v) g (fun n => t (σ n))
  have mb : mass (k/2) B = 1 := by
    have hm := g.mass
    simp_rw [m] at hm
    exact hm.unique (Near.const 1)
  exact z.claim (area_pos mb) (build_degree _ _) lo hi

end CellAverage

import MaxCorner

/-!
For a sequence normalized at the corner the coefficients might seem
unbounded. Pass first to a limit after normalizing by coefficient mass.
The corner condition ensures that the discarded scale tends to a nonzero
value, so cancellation recovers convergence at the original scale.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {x y v : ℕ → ℝ} {a b u : ℝ} {Q : ℝ → Poly}

theorem Near.cancel_scale (h : Near x a) (ne : a ≠ 0)
    (g : Near (fun i => x i * y i) (a*b)) : Near y b := by
  intro ε he
  have t : 0 < |a|/2 := half_pos (abs_pos.mpr ne)
  obtain ⟨N,away⟩ := (Near.const (|a|/2)).after_lt h.norm (half_lt_self (abs_pos.mpr ne))
  have d := g.sub (h.mul (Near.const b))
  rw [sub_self] at d
  obtain ⟨M,small⟩ := d _ (mul_pos t he)
  refine ⟨max N M,fun i hi => ?_⟩
  have f : |a|/2 < |x i| := away i (le_of_max_le_left hi)
  have z : |x i*y i-x i*b-0| < |a|/2 * ε := small i (le_of_max_le_right hi)
  rw [sub_zero,← mul_sub,abs_mul] at z
  exact lt_of_mul_lt_mul_left (z.trans (mul_lt_mul_of_pos_right f he)) (abs_nonneg _)

def CornerFamily (n : ℕ) (Q : ℝ → Poly) : Prop :=
  ∀ u, 0 < u → u ≤ 1 → BestRoot n u (Q u) ∧ val (Q u) 1 1 = 1

theorem CornerFamily.subsequence (fam : CornerFamily n Q) (c : CornerCondition n)
    (lo : 0 < u) (hi : u ≤ 1) (hv : interiorSeq v) (lim : Near v u) :
    ∃ σ : ℕ → ℕ, TendsPoly (fun i => Q (v (σ i))) (Q u) := by
  have h (i : ℕ) := fam (v i) (hv i).1 (hv i).2
  choose A t hA scale using fun i => (h i).1.degree.unit_table (h i).1.nonzero
  obtain ⟨σ,hσ,p,dp,np,conv⟩ := unit_compact hA
  have eq (i : ℕ) : residual (v i) (squareRate n (v i)) (square (build n (A i))) = 0 := by
    rw [scale i]
    exact rescale_zero (h i).1.degree (h i).1.zero _
  have z := near_square_zero (lim.comp hσ) ((squareRate_along n u lo hi v hv lim).comp hσ) dp
    (fun _ => build_degree _ _) conv (fun i => eq (σ i))
  have nz := c u lo hi p dp np z
  have norm : Near (fun i => t (σ i)) (val p 1 1) := by
    have e (i : ℕ) : val (build n (A i)) 1 1 = t i := by
      rw [scale i]
      change t i * val (Q (v i)) 1 1 = t i
      rw [(h i).2,mul_one]
    have near : Near (fun i => val (build n (A (σ i))) 1 1) (val p 1 1) := conv _
    simp_rw [e] at near
    exact near
  obtain ⟨b,corner⟩ := fam u lo hi
  refine ⟨σ,fun w => ?_⟩
  apply norm.cancel_scale nz
  have r := conv w
  simp_rw [scale,c.proportional lo hi b corner dp z w] at r
  exact r

theorem CornerFamily.along (fam : CornerFamily n Q) (c : CornerCondition n)
    (w : Table) : Along (fun u => Q u w) := by
  intro u lo hi v hv lim
  apply near_of_selections
  intro σ hσ
  obtain ⟨τ,t⟩ := fam.subsequence c lo hi (fun i => hv _) (lim.comp hσ)
  exact ⟨τ,t w⟩

theorem via_square_corner : SquareCornerTest := by
  intro n c
  obtain ⟨Q,hQ⟩ := c.select
  refine ⟨Q,?_,CornerFamily.along hQ c⟩
  intro u lo hi
  obtain ⟨b,corner⟩ := hQ u lo hi
  exact ⟨b,corner,fun _ d z => c.proportional lo hi b corner d z⟩

end CellAverage

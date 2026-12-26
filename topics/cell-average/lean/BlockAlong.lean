import MaxAlong
import BlockAttain

/-!
When corner evaluation is nonzero on every nonzero optimizing
polynomial, the maximizing space is a line. Subtracting a suitable
multiple of a normalized optimizer leaves a zero at the corner.
-/
noncomputable section
namespace CellAverage

variable {n : ℕ} {u : ℝ} {q p : Poly}

theorem BlockCorner.attain (c : BlockCorner n) (lo : 0 < u) (hi : u ≤ 1) :
    ∃ q, BlockRoot n u q ∧ val q 1 1 = 1 := by
  obtain ⟨p,h⟩ := block_exists n lo hi
  have cp := c u lo hi p h
  let q := rescale p (val p 1 1)⁻¹
  have eq : val q 1 1 = 1 := inv_mul_cancel₀ cp
  have ne : q ≠ 0 := by
    intro e
    rw [e] at eq
    exact zero_ne_one eq
  exact ⟨q,block_of_zero lo hi (h.degree.constMul _) (h.block.scale _) ne (rescale_zero h.degree h.zero _),eq⟩

theorem BlockCorner.proportional (c : BlockCorner n) (lo : 0 < u) (hi : u ≤ 1)
    (b : BlockRoot n u q) (corner : val q 1 1 = 1) (dp : Degree n p) (bp : Block n p)
    (z : residual u (blockRate n u) (square p) = 0) (w : Table) :
    p w = val p 1 1 * q w := by
  let t := -val p 1 1
  let r : Poly := fun v => p v + t*q v
  have d : Degree n r := dp.plus (b.degree.constMul t)
  have vanish : residual u (blockRate n u) (square r) = 0 := by
    unfold r
    rw [dp.residual_variation b.degree,z,b.annQ p dp,b.zero]
    ring
  have h : r = 0 := by
    by_contra ne
    apply c u lo hi r (block_of_zero lo hi d (bp.combine b.block t) ne vanish)
    change val p 1 1 + t*val q 1 1 = 0
    rw [corner]
    unfold t
    ring
  have g : p w + (-val p 1 1)*q w = 0 := congrFun h w
  linarith only [g]

theorem BlockCorner.select (c : BlockCorner n) :
    ∃ Q : ℝ → Poly, ∀ u, 0 < u → u ≤ 1 → BlockRoot n u (Q u) ∧ val (Q u) 1 1 = 1 := by
  have pick (u : ℝ) : ∃ q, 0 < u → u ≤ 1 → BlockRoot n u q ∧ val q 1 1 = 1 := by
    by_cases h : 0 < u ∧ u ≤ 1
    · obtain ⟨q,hq⟩ := c.attain h.1 h.2
      exact ⟨q,fun _ _ => hq⟩
    exact ⟨0,fun hu hl => (h ⟨hu,hl⟩).elim⟩
  choose Q hQ using pick
  exact ⟨Q,hQ⟩

variable {v : ℕ → ℝ} {Q : ℝ → Poly}

def BlockFamily (n : ℕ) (Q : ℝ → Poly) : Prop :=
  ∀ u, 0 < u → u ≤ 1 → BlockRoot n u (Q u) ∧ val (Q u) 1 1 = 1

theorem BlockFamily.subsequence (fam : BlockFamily n Q) (c : BlockCorner n)
    (lo : 0 < u) (hi : u ≤ 1) (hv : interiorSeq v) (lim : Near v u) :
    ∃ σ : ℕ → ℕ, TendsPoly (fun i => Q (v (σ i))) (Q u) := by
  have h (i : ℕ) := fam (v i) (hv i).1 (hv i).2
  choose A t hA scale using fun i => (h i).1.degree.unit_table (h i).1.nonzero
  obtain ⟨σ,hσ,p,dp,np,conv⟩ := unit_compact hA
  have eq (i : ℕ) : residual (v i) (blockRate n (v i)) (square (build n (A i))) = 0 := by
    rw [scale i]
    exact rescale_zero (h i).1.degree (h i).1.zero _
  have z := near_square_zero (lim.comp hσ) ((blockRate_along n u lo hi v hv lim).comp hσ) dp
    (fun _ => build_degree _ _) conv (fun i => eq (σ i))
  have bp : Block n p := conv.block (fun i => by
    rw [scale]; exact (h _).1.block.scale _)
  have nz := c u lo hi p (block_of_zero lo hi dp bp np z)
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
  simp_rw [scale,c.proportional lo hi b corner dp bp z w] at r
  exact r

theorem BlockFamily.along (fam : BlockFamily n Q) (c : BlockCorner n)
    (w : Table) : Along (fun u => Q u w) := by
  intro u lo hi v hv lim
  apply near_of_selections
  intro σ hσ
  obtain ⟨τ,t⟩ := fam.subsequence c lo hi (fun i => hv _) (lim.comp hσ)
  exact ⟨τ,t w⟩

theorem via_block_corner : BlockCornerTest := by
  intro n c
  obtain ⟨Q,hQ⟩ := c.select
  refine ⟨Q,?_,BlockFamily.along hQ c⟩
  intro u lo hi
  obtain ⟨b,corner⟩ := hQ u lo hi
  exact ⟨b,corner,fun _ d bp z => c.proportional lo hi b corner d bp z⟩

end CellAverage

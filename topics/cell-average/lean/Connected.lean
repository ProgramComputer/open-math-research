import SelectNodes

noncomputable section
namespace CellAverage

def stepSize (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem stepSize_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity

theorem stepSize_small {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ n : ℕ, n ≥ N → stepSize n < ε := by
  obtain ⟨N,z⟩ := exists_nat_gt (1/ε)
  refine ⟨N,fun j hj => ?_⟩
  have a : (N:ℝ) ≤ j := by exact_mod_cast hj
  apply (div_lt_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr
  linarith only [mul_le_mul_of_nonneg_right a he.le,(div_lt_iff₀ he).mp z,he]

theorem near_left {s x : ℝ} (h : x < s) :
    ∃ u : ℕ → ℝ, (∀ i, x ≤ u i ∧ u i < s) ∧ Near u s := by
  let u (i : ℕ) := max x (s - stepSize i)
  have hu (i : ℕ) : u i < s := max_lt h (sub_lt_self _ (stepSize_pos i))
  refine ⟨u,fun i => ⟨le_max_left _ _,hu i⟩,?_⟩
  intro ε he
  obtain ⟨N,z⟩ := stepSize_small he
  refine ⟨N,fun i hi => ?_⟩
  have b : s-stepSize i ≤ u i := le_max_right _ _
  exact abs_lt.mpr ⟨by linarith only [b,z i hi],by linarith only [hu i,he]⟩

theorem near_inf {S : Set ℝ} (h : S.Nonempty) (b : BddBelow S) :
    ∃ u : ℕ → ℝ, (∀ i, u i ∈ S) ∧ Near u (sInf S) := by
  have pick (i : ℕ) : ∃ y ∈ S, y < sInf S + stepSize i := by
    by_contra! e
    have hh := le_csInf h e
    linarith only [stepSize_pos i,hh]
  choose u hu top using pick
  refine ⟨u,hu,?_⟩
  intro ε he
  obtain ⟨N,z⟩ := stepSize_small he
  refine ⟨N,fun i hi => ?_⟩
  have m := csInf_le b (hu i)
  exact abs_lt.mpr ⟨by linarith only [m,he],by linarith only [top i,z i hi]⟩

/-- A sequentially closed and relatively open subset containing 1
contains the entire interval (0,1]. Closure at 1 is automatic. -/
theorem propagate_interval (G : ℝ → Prop) (start : G 1)
    (closed : ∀ u, 0 < u → u < 1 → ∀ v, interiorSeq v → Near v u → (∀ i, G (v i)) → G u)
    (opened : ∀ u, 0 < u → u ≤ 1 → ∀ v, interiorSeq v → Near v u → G u →
      After (fun i => G (v i))) (t : ℝ) (lo : 0 < t) (hi : t ≤ 1) : G t := by
  let S : Set ℝ := {x | t ≤ x ∧ x ≤ 1 ∧ G x}
  have h : (1:ℝ) ∈ S := ⟨hi,le_rfl,start⟩
  have non : S.Nonempty := ⟨1,h⟩
  have low : ∀ x ∈ S, t ≤ x := fun _ hx => hx.1
  have b : BddBelow S := ⟨t,fun _ hx => hx.1⟩
  have f := le_csInf non low
  have e := csInf_le b h
  have z : G (sInf S) := by
    rcases e.eq_or_lt with g | g
    · rw [g]; exact start
    obtain ⟨u,v,w⟩ := near_inf non b
    exact closed _ (lo.trans_le f) g u (fun i => ⟨lo.trans_le (v i).1,(v i).2.1⟩)
      w (fun i => (v i).2.2)
  rcases f.eq_or_lt with g | g
  · exact g.symm ▸ z
  obtain ⟨u,v,w⟩ := near_left g
  have a (i : ℕ) := ((v i).2.le.trans e)
  obtain ⟨N,r⟩ := opened _ (lo.trans_le f) e u
    (fun i => ⟨lo.trans_le (v i).1,a i⟩) w z
  exact False.elim ((v N).2.not_ge (csInf_le b ⟨(v N).1,a N,r N le_rfl⟩))

end CellAverage

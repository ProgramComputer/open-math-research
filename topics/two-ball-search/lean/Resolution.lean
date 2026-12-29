import Induction

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

variable {m : ℝ}

theorem Top.positive (t : Top s u l m) (hp : Pos s c) :
    0 < W c s - W c u := by
  have d := pos_sum (s := s \ u) (c := c) (fun i hi => hp _ (mem_sdiff.mp hi).1) t.ne
  rw [split_sum t.sub] at d
  have r : 0 ≤ D c u := sum_nonneg fun i hi => (hp _ (t.sub hi)).le
  have q : 0 ≤ Q c (s \ u) := sum_nonneg fun _ _ => sq_nonneg _
  have g : Q c (s \ u) + Q c u = Q c s := sum_sdiff t.sub
  unfold W
  linarith only [q,g,mul_pos d (show 0 < D c s + D c u by linarith)]

theorem Top.interval (t : Top s u l m) (hd : Desc s l) (c : ℕ → ℝ) :
    ∃ r ∈ s, ∀ i ∈ s, ∀ j ∈ s, weights c r i j = outside u (w c) i j := by
  let r := (s \ u).max' t.ne
  have hr : r ∈ s \ u := max'_mem _ _
  have e : ∀ i ∈ s, (i ∈ u ↔ r < i) := by
    intro i hi
    refine ⟨t.past hd r hr i,fun a => ?_⟩
    by_contra h
    exact a.not_ge (le_max' _ _ (mem_sdiff.mpr ⟨hi,h⟩))
  refine ⟨r,(mem_sdiff.mp hr).1,fun i hi j hj => ?_⟩
  simp only [weights,outside,w,e i hi,e j hj,← lt_min_iff]
  rcases le_or_gt (min i j) r with h|h
  · simp [h,h.not_gt]
  simp [h,h.not_ge]

theorem normalize (hp : Pos s c) (t : Top s u l m) (g : Good s c l)
    {r : ℕ} (hr : ∀ i ∈ s, ∀ j ∈ s, weights c r i j = outside u (w c) i j) :
    let q := fun i j => weights c r i j / mass s (weights c r)
    law s q ∧ ∀ P : Play, m ≤ bill s c q P := by
  let a := mass s (weights c r)
  have eq : a = W c s - W c u := by
    rw [show a = mass s (outside u (w c)) from mass_eq hr,
        mass_outside t.sub,mass_w,mass_w]
  have ha : 0 < a := eq.symm ▸ t.positive hp
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi j hj
    have z := outside_weights hp u i hi j hj
    change 0 ≤ weights c r i j / a ∧ weights c r i j / a = weights c r j i / a
    rw [hr i hi j hj,hr j hj i hi]
    exact ⟨div_nonneg z.1 ha.le,congrArg (· / a) z.2⟩
  · simp only [div_eq_mul_inv,mass_scale]
    exact mul_inv_cancel₀ ha.ne'
  intro P
  have b := lower t.sub hp P
  have z : m * a ≤ bill s c (outside u (w c)) P := by
    rw [eq]
    linarith only [b,t.identity hp g]
  have y : m ≤ bill s c (outside u (w c)) P / a := (le_div_iff₀ ha).mpr z
  rw [div_eq_mul_inv,bill,← mass_scale] at y
  exact y.trans (le_of_eq (mass_eq fun i hi j hj => by simp only [hr i hi j hj,div_eq_mul_inv,a]; ring))

theorem resolution : Claim := by
  intro s c hs hp hd
  obtain ⟨l,g⟩ := optimal_levels s c hp hd
  obtain ⟨u,m,t⟩ := top_exists hs l
  obtain ⟨r,hr,q⟩ := t.interval g.sorted c
  refine ⟨r,m,hr,normalize hp t g q,?_⟩
  intro p hp'
  obtain ⟨P,_,h⟩ := g.upper p hp'.1
  have e : mass s (fun i j => p i j * m) = m := by rw [mass_scale,hp'.2,one_mul]
  exact ⟨P,h.trans ((mass_mono (g := fun i j => p i j * m)
    (fun i hi j hj => mul_le_mul_of_nonneg_left (max_le (t.le i hi) (t.le j hj))
      (hp'.1 _ hi _ hj).1)).trans e.le)⟩

#print axioms resolution

end PairSearch
end

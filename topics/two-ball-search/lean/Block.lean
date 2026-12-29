import Levels

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

theorem outside_weights (hp : Pos s c) (u : Finset ℕ) : Weights s (outside u (w c)) := by
  intro i hi j hj
  simp only [outside,w]
  simp only [and_comm (a := j ∈ u) (b := i ∈ u),mul_comm (c j) (c i)]
  split <;> simp [mul_nonneg (hp _ hi).le (hp _ hj).le]

theorem inside_weights (hp : Pos s c) (u : Finset ℕ) : Weights s (inside u (w c)) := by
  intro i hi j hj
  simp only [inside,w]
  simp only [and_comm (a := j ∈ u) (b := i ∈ u),mul_comm (c j) (c i)]
  split <;> simp [mul_nonneg (hp _ hi).le (hp _ hj).le]

theorem lower (hu : u ⊆ s) (hp : Pos s c) (p : Play) :
    J c s - (J c u + (D c s - D c u) * W c u) ≤
      bill s c (outside u (w c)) p := by
  unfold bill
  rw [mass_outside_mul hu]
  apply sub_le_sub
  · exact (equalizer s c p).ge
  rw [← equalizer u c p,← mass_w,mul_comm (D c s - D c u),← mass_scale,bill,← mass_add]
  apply mass_mono
  intro i hi j hj
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (restricted_cost hu hp p)
    (mul_nonneg (hp _ (hu hi)).le (hp _ (hu hj)).le)

theorem suffix_identity (hu : u ⊆ s) (hp : Pos s c) (g : Good s c l)
    (hs : ∀ x ∈ s \ u, ∀ y ∈ u, l y < l x) :
    charge u c l = J c u + (D c s - D c u) * W c u := by
  obtain ⟨p,r,b⟩ := g.upper _ (inside_weights hp u)
  unfold bill at b
  rw [mass_inside_mul hu,mass_inside_mul hu] at b
  apply le_antisymm
  · obtain ⟨q,_,a⟩ := g.upper _ (outside_weights hp u)
    have d := (lower hu hp q).trans a
    rw [mass_outside_mul hu] at d
    change _ ≤ charge s c l - charge u c l at d
    rw [g.balance] at d
    linarith only [d]
  · rw [← equalizer u c p,← mass_w,mul_comm (D c s - D c u),← mass_scale,bill,← mass_add]
    refine le_trans (le_of_eq (mass_eq ?_)) b
    intro i hi j hj
    rw [early_cost hu hi hj (fun x hx y hy => r x (mem_sdiff.mp hx).1 y (hu hy) (hs _ hx _ hy)),mul_add]

structure Top (s u : Finset ℕ) (l : ℕ → ℝ) (m : ℝ) : Prop where
  sub : u ⊆ s
  ne : (s \ u).Nonempty
  small : ∀ i ∈ u, l i < m
  big : ∀ i ∈ s \ u, l i = m

variable {m : ℝ}

theorem top_exists (hs : s.Nonempty) (l : ℕ → ℝ) : ∃ u m, Top s u l m := by
  obtain ⟨i,hi,h⟩ := exists_max_image s l hs
  let u := s.filter fun j => l j < l i
  refine ⟨u,l i,filter_subset _ _,⟨i,mem_sdiff.mpr ⟨hi,by simp [u]⟩⟩,
    fun j hj => (mem_filter.mp hj).2,?_⟩
  intro j hj
  obtain ⟨a,b⟩ := mem_sdiff.mp hj
  exact le_antisymm (h j a) (le_of_not_gt fun g => b (mem_filter.mpr ⟨a,g⟩))

theorem Top.le (h : Top s u l m) (i : ℕ) (hi : i ∈ s) : l i ≤ m := by
  by_cases g : i ∈ u
  · exact (h.small i g).le
  exact (h.big i (mem_sdiff.mpr ⟨hi,g⟩)).le

theorem Top.past (h : Top s u l m) (hd : Desc s l) (i : ℕ) (hi : i ∈ s \ u)
    (j : ℕ) (hj : j ∈ u) : i < j := by
  exact lt_of_not_ge fun hji => (h.small j hj).not_ge
    ((h.big i hi).symm.le.trans (hd j (h.sub hj) i (mem_sdiff.mp hi).1 hji))

theorem Top.level (h : Top s u l m) (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s)
    (he : ¬ (i ∈ u ∧ j ∈ u)) : L l i j = m := by
  apply le_antisymm (max_le (h.le i hi) (h.le j hj))
  by_cases a : i ∈ u
  · rw [← h.big j (mem_sdiff.mpr ⟨hj,fun b => he ⟨a,b⟩⟩)]
    exact le_max_right _ _
  rw [← h.big i (mem_sdiff.mpr ⟨hi,a⟩)]
  exact le_max_left _ _

theorem Top.identity (h : Top s u l m) (hp : Pos s c) (g : Good s c l) :
    J c s = J c u + (D c s - D c u) * W c u + m * (W c s - W c u) := by
  have e : ∀ x ∈ s \ u, ∀ y ∈ u, l y < l x :=
    fun x hx y hy => by rw [h.big x hx]; exact h.small y hy
  have f : mass s (fun i j => outside u (w c) i j * L l i j) = mass s (outside u (w c)) * m := by
    rw [← mass_scale]
    refine mass_eq fun i hi j hj => ?_
    unfold outside
    split
    · simp
    next a => rw [h.level i hi j hj a]
  rw [mass_outside_mul h.sub,mass_outside h.sub,mass_w,mass_w] at f
  change charge s c l - charge u c l = _ at f
  rw [g.balance,suffix_identity h.sub hp g e] at f
  linarith only [f]

end PairSearch
end

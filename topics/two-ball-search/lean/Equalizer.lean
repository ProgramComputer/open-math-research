import Basic

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

/-- Against product weights the order of a one-ball search is irrelevant.
Each unordered pair contributes one cross term. -/
theorem one_ball (s : Finset ℕ) (c : ℕ → ℝ) (p : Ranking) :
    (∑ j ∈ s, c j * (c j + ∑ h ∈ s, if p.lt h j then c h else 0)) = W c s := by
  let A := fun j h => c j * (if p.lt h j then c h else 0)
  have e : ∀ j h, A j h + A h j = c j * c h - (if j = h then c j ^ 2 else 0) := by
    intro j h
    by_cases g : j = h
    · subst j
      simp [A,p.irrefl,sq]
    rcases p.total g with r|r <;> simp [A,g,r,p.asymm r,mul_comm]
  have t : 2 * (∑ j ∈ s, ∑ h ∈ s, A j h) = (D c s)^2 - Q c s := by
    rw [two_mul]
    conv_lhs => rhs; rw [sum_comm]
    simp only [← sum_add_distrib]
    conv_lhs => arg 2; ext h; arg 2; ext j; rw [e]
    simp [sum_sub_distrib,← mul_sum,← sum_mul,D,Q,sq]
  simp only [mul_add,mul_sum,sum_add_distrib]
  unfold W
  unfold A at t
  unfold Q at *
  simp only [sq] at *
  linarith only [t]

theorem hit_extra (hx : x ∉ s) (p : Play) (i j : ℕ) :
    hit (insert x s) c p i j = hit s c p i j +
      if p.first.lt x i ∨ (p.last i).lt x j then c x else 0 := by
  simp only [hit,sum_insert hx]
  ring

theorem cost_extra (hx : x ∉ s) (hc : 0 ≤ c x) (p : Play) (i j : ℕ) :
    cost (insert x s) c p i j ≤ cost s c p i j + c x := by
  unfold cost
  split <;> rw [hit_extra hx] <;> split <;> linarith

theorem cost_extra_first (hx : x ∉ s) (hi : p.first.lt x i) (hj : p.first.lt x j) :
    cost (insert x s) c p i j = cost s c p i j + c x := by
  unfold cost
  split <;> rw [hit_extra hx] <;> simp [hi,hj]

theorem cost_row (s : Finset ℕ) (c : ℕ → ℝ) (p : Play) (x j : ℕ)
    (h : ∀ i ∈ s, ¬p.first.lt i x) (hj : j ∈ s) :
    cost s c p x j = c x + (c j + ∑ k ∈ s, if (p.last x).lt k j then c k else 0) := by
  rw [hit_of_first (h j hj),hit,add_assoc]
  congr 2
  exact sum_congr rfl fun k hk => by simp [h k hk]

theorem full_row (s : Finset ℕ) (c : ℕ → ℝ) (p : Play) (x : ℕ)
    (h : ∀ i ∈ s, ¬p.first.lt i x) :
    (∑ j ∈ s, w c x j * cost s c p x j) = c x * (c x * D c s + W c s) := by
  rw [← one_ball s c (p.last x),D,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [cost_row s c p x j h hj,w]
  ring

theorem full_insert (hx : x ∉ s) (h : ∀ i ∈ s, p.first.lt x i) :
    bill (insert x s) c (w c) p = bill s c (w c) p + c x * W c s +
      c x * (c x * D c (insert x s) + W c (insert x s)) := by
  have hh : ∀ i ∈ insert x s, ¬p.first.lt i x := by
    intro i hi
    rcases mem_insert.mp hi with rfl|e
    · exact p.first.irrefl _
    exact p.first.asymm (h _ e)
  unfold bill
  rw [mass_insert hx (fun i _ => by rw [cost_swap _ _ _ i x]; simp only [w,mul_comm]),full_row _ _ p x hh]
  congr 1
  rw [mul_comm (c x),← mass_w,← mass_scale,← mass_add]
  exact mass_eq fun i hi j hj => by rw [cost_extra_first hx (h i hi) (h j hj),mul_add]

theorem equalizer (s : Finset ℕ) (c : ℕ → ℝ) (p : Play) :
    bill s c (w c) p = J c s := by
  refine Finset.strongInductionOn s ?_
  · intro s ih
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [bill,mass,J,D,Q,R]
    obtain ⟨i,hi,he⟩ := p.first.first_in s hs
    have g : ∀ j ∈ s.erase i, p.first.lt i j := fun j hj =>
      he j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
    have r := full_insert (c := c) (notMem_erase i s) g
    rw [ih _ (erase_ssubset hi),← J_insert (notMem_erase i s),insert_erase hi] at r
    exact r

end PairSearch
end

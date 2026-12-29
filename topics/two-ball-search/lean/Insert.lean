import Ranking

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}

variable {r : ℝ} {t : ℕ → ℝ} {q : Ranking}

theorem inject_hit (hx : x ∉ s) (h : Follows s t p) (hi : i ∈ s) (hj : j ∈ s)
    (tx : t x = 0) (hr : 0 < r) :
    hit (insert x s) c (inject p x t r q) i j =
      hit s c p i j + c x * (1 - flag (t i) r) := by
  have a : i ≠ x := fun e => hx (e ▸ hi)
  have b : j ≠ x := fun e => hx (e ▸ hj)
  have f : hit s c (inject p x t r q) i j = hit s c p i j := by
    unfold hit
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have e : k ≠ x := fun g => hx (g ▸ hk)
    simp only [injection_order hx h hk hi]
    simp [inject,promote,a,b,e]
  have g : ¬ ((inject p x t r q).last i).lt x j := by simp [inject,a,promote,b]
  rw [hit_extra hx,f,late tx hr a]
  by_cases y : r ≤ t i
  · simp [g,flag,y,not_lt.mpr y]
  simp [g,flag,y,lt_of_not_ge y]

theorem inject_old (hx : x ∉ s) (h : Follows s t p) (hi : i ∈ s) (hj : j ∈ s)
    (tx : t x = 0) (hr : 0 < r) :
    cost (insert x s) c (inject p x t r q) i j =
      cost s c p i j + c x * (1 - flag (max (t i) (t j)) r) := by
  by_cases e : p.first.lt j i
  · simp only [cost,injection_order hx h hj hi,e,↓reduceIte, max_eq_right (h _ hj _ hi e)]
    exact inject_hit hx h hj hi tx hr
  have he : t j ≤ t i := by
    by_cases g : i = j
    · exact le_of_eq (congrArg t g.symm)
    exact h _ hi _ hj ((p.first.total g).resolve_right e)
  simp only [cost,injection_order hx h hj hi,e,↓reduceIte, max_eq_left he]
  exact inject_hit hx h hi hj tx hr

theorem new_miss (hx : x ∉ s) (tx : t x = 0) (hr : 0 < r) (hj : r ≤ t j) :
    cost (insert x s) c (inject p x t r q) x j = D c (insert x s) + c j := by
  have a : j ≠ x := fun e => by rw [e,tx] at hj; linarith
  have g : (inject p x t r q).first.lt j x := (early tx hr).mpr hj
  rw [cost,ite_eq_left_iff.mpr (fun h => (h g).elim),hit,sum_insert hx,D_insert hx]
  have k : ∀ i ∈ s, ((inject p x t r q).last j).lt i x := by
    intro i hi
    have b : i ≠ x := fun e => hx (e ▸ hi)
    simp [inject,promote,a,b]
  rw [sum_congr (s₁ := s) (s₂ := s) rfl (g := c) (fun i hi => by simp [k i hi])]
  simp only [((inject p x t r q).first.asymm g),Ranking.irrefl,or_self,↓reduceIte,D]
  ring

theorem new_hit (tx : t x = 0) (hr : 0 < r) (hj : t j < r) :
    cost (insert x s) c (inject p x t r q) x j =
      c x + c j + ∑ h ∈ insert x s, if r ≤ t h ∨ q.lt h j then c h else 0 := by
  have g : ¬ (inject p x t r q).first.lt j x := by rw [early tx hr];exact hj.not_ge
  rw [hit_of_first g,hit]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [early tx hr]
  simp [inject]

theorem follow_lag {v : ℝ} (hx : x ∉ s) (ha : 0 < c x) (h : Respects s l p) :
    Follows s (lag x (c x) v l) p := by
  intro i hi j hj e
  refine lag_mono (fun g => hx (g ▸ hi)) (fun g => hx (g ▸ hj)) ha ?_
  exact le_of_not_gt fun t => p.first.asymm e (h j hj i hi t)

theorem respects_insert {v : ℝ} (hx : x ∉ s) (ha : 0 < c x) (h : Respects s l p)
    (hr : 0 < r) :
    Respects (insert x s) (price x (c x) v l) (inject p x (lag x (c x) v l) r q) := by
  intro i hi j hj e
  rcases mem_insert.mp hj with g|hj'
  · rw [g,price_top] at e
    exact (e.not_ge (price_le ..)).elim
  have b : j ≠ x := fun g => hx (g ▸ hj')
  rcases mem_insert.mp hi with g|hi'
  · subst i
    rw [late (by simp [lag]) hr b]
    rw [price_top] at e
    simp only [price,b,↓reduceIte] at e
    have eq : c x + l j < v := lt_of_not_ge fun f => by rw [min_eq_left f] at e;exact lt_irrefl _ e
    simp only [lag,b,↓reduceIte,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr eq.le) ha.le)]
    exact hr
  have a : i ≠ x := fun g => hx (g ▸ hi')
  rw [injection_order hx (follow_lag hx ha h) hi' hj']
  exact h _ hi' _ hj' (lt_of_not_ge fun e' => e.not_ge (price_mono b a e'))

end PairSearch
end

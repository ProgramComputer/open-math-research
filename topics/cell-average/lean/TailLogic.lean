import NearMoments

namespace CellAverage

def After (P : ℕ → Prop) : Prop := ∃ N, ∀ i ≥ N, P i

variable {P Q : ℕ → Prop} {x y : ℕ → ℝ} {s r : ℝ}

theorem After.mp (h : After P) (f : ∀ i, P i → Q i) : After Q := by
  obtain ⟨N,g⟩ := h
  exact ⟨N,fun i hi => f i (g i hi)⟩

theorem After.and (h : After P) (g : After Q) : After (fun i => P i ∧ Q i) := by
  obtain ⟨N,a⟩ := h
  obtain ⟨M,b⟩ := g
  exact ⟨max N M,fun i hi => ⟨a i (le_of_max_le_left hi),b i (le_of_max_le_right hi)⟩⟩

theorem after_all (m : ℕ) (F : ℕ → ℕ → Prop)
    (h : ∀ j < m, After (fun i => F i j)) : After (fun i => ∀ j < m, F i j) := by
  induction m with
  | zero => exact ⟨0,fun _ _ j hj => False.elim (by omega)⟩
  | succ m ih =>
    apply ((ih (fun j hj => h j (by omega))).and (h m (by omega))).mp
    intro i a j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with v|rfl
    · exact a.1 _ v
    exact a.2

theorem Near.after_lt (h : Near x s) (g : Near y r) (e : s < r) : After (fun i => x i < y i) := by
  have z := h.sub g
  obtain ⟨N,f⟩ := z _ (sub_pos.mpr e)
  refine ⟨N,fun i hi => ?_⟩
  have a : (x i - y i) - (s-r) < r-s := (abs_lt.mp (f i hi)).2
  linarith only [a]

theorem Near.after_ne (h : Near x s) (g : Near y r) (e : s ≠ r) : After (fun i => x i ≠ y i) := by
  rcases e.lt_or_gt with u|u
  · exact (h.after_lt g u).mp (fun _ a => a.ne)
  exact (g.after_lt h u).mp (fun _ a => a.ne')

theorem Near.eq_zero (h : Near x s) (e : ∀ i, x i = 0) : s = 0 := by
  have g : x = (fun _ => 0) := funext e
  rw [g] at h
  exact h.unique (Near.const 0)

end CellAverage

import Start

noncomputable section

namespace AdmissionClaim
variable {m : ℕ}

/-- Every job is accepted inside the time window on a machine with index below k. -/
def Inside (s : Schedule m) (l u : ℝ) (k : ℕ) : Prop :=
  ∀ e ∈ s, ∃ a, e.2 = some a ∧ a.machine.val < k ∧ l ≤ a.start ∧ a.start + e.1.p ≤ u

/-- A new block on machine k cannot conflict with reservations on the first k machines. -/
private lemma join_machine {xs ys : List Job} {s t : Schedule m} {l u : ℝ} {k : ℕ}
    (hf : Feasible xs s) (hi : Inside s l u k) (hg : Feasible ys t)
    (hn : ∀ e ∈ t, ∃ a, e.2 = some a ∧ a.machine.val = k ∧ l ≤ a.start ∧
      a.start + e.1.p ≤ u) :
    Feasible (xs ++ ys) (s ++ t) ∧ Inside (s ++ t) l u (k+1) := by
  constructor
  · apply join hf hg
    intro e he f hf'
    obtain ⟨a, ea, ha, _⟩ := hi e he
    obtain ⟨b, fb, hb, _⟩ := hn f hf'
    unfold Compatible
    rw [ea, fb]
    intro h
    rw [h, hb] at ha
    exact (lt_irrefl _ ha).elim
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨a, ea, ha, h⟩ := hi e he
      exact ⟨a, ea, Nat.lt_succ_of_lt ha, h⟩
    · obtain ⟨a, ea, ha, h⟩ := hn e he
      exact ⟨a, ea, by rw [ha]; exact Nat.lt_succ_self k, h⟩

private def book (i : Job) (q : Fin m) (x : ℝ) : Entry m := (i, some ⟨q, x⟩)

/-- The common input can be scheduled later in any free interval of length T. -/
lemma make_prefix {T : ℝ} (ht : 4 < T) (k : ℕ) (hk : k ≤ m) :
    ∃ xs : List Job, Stream xs ∧ Early xs 1 ∧ xs.length = k ∧
      (∀ j ∈ xs, j.p = T ∧ j.d = 7*T) ∧
      ∀ g : ℝ, 1 ≤ g → g + T ≤ 7*T →
        ∃ s : Schedule m, Feasible xs s ∧ load s = (k:ℝ)*T ∧ Inside s g (g+T) k := by
  induction k with
  | zero =>
    refine ⟨[], by simp [Stream, Legal], by simp [Early], rfl, by simp, ?_⟩
    intro g _ _
    exact ⟨[], by simp [Feasible], by simp [load], by simp [Inside]⟩
  | succ k ih =>
    obtain ⟨xs, hs, he, hl, hp, ho⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨r, hr, h₀, h₁⟩ := later he (show (0 : ℝ) < 1 by norm_num)
    let j : Job := ⟨r, T, 7*T⟩
    refine ⟨xs ++ [j], grow hs hr ?_, ?_, by simp [hl], ?_, ?_⟩
    · change 0 ≤ r ∧ 0 < T ∧ r + 2*T ≤ 7*T
      exact ⟨h₀.le, by linarith, by linarith⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact he i hi
      · rw [List.mem_singleton.mp hi]
        exact h₁
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hp i hi
      · rw [List.mem_singleton.mp hi]
        exact ⟨rfl, rfl⟩
    · intro g hg hd
      obtain ⟨s, hf, hv, hi⟩ := ho g hg hd
      let q : Fin m := ⟨k, hk⟩
      have hj : Feasible [j] [book j q g] := by
        refine ⟨rfl, ?_, by simp⟩
        intro e h
        rw [List.mem_singleton.mp h]
        exact ⟨h₁.le.trans hg, hd⟩
      obtain ⟨hf', hi'⟩ := join_machine hf hi hj (by
        intro e h
        rw [List.mem_singleton.mp h]
        exact ⟨⟨q,g⟩, rfl, rfl, le_rfl, le_rfl⟩)
      refine ⟨_, hf', ?_, hi'⟩
      rw [append_load, hv]
      simp [load, value, book, j, add_mul]

/-- Order the pair by its centers. The earlier job runs from release to center.
The other runs from center to center plus its processing time. -/
lemma add_pair {a b : ℝ} {k : ℕ} (hk : k < m) {xs : List Job} {s : Schedule m}
    (hf : Feasible xs s) (hi : Inside s (a+1) (2*b-a) k) {i j : Job}
    (u : a+1 ≤ i.r ∧ b-a-3 ≤ i.p ∧ i.r + 2*i.p ≤ i.d ∧ i.d ≤ 2*b-a)
    (v : a+1 ≤ j.r ∧ b-a-3 ≤ j.p ∧ j.r + 2*j.p ≤ j.d ∧ j.d ≤ 2*b-a)
    (hab : 4 < b-a) :
    ∃ t : Schedule m, Feasible (xs ++ [i,j]) t ∧ Inside t (a+1) (2*b-a) (k+1) ∧
      load s + 2*(b-a-3) ≤ load t := by
  obtain ⟨ri, pi, di, ui⟩ := u
  obtain ⟨rj, pj, dj, uj⟩ := v
  obtain ⟨x, y, ix, xd, jy, yd, separate⟩ :
      ∃ x y : ℝ, i.r ≤ x ∧ x + i.p ≤ i.d ∧ j.r ≤ y ∧ y + j.p ≤ j.d ∧
        (x + i.p ≤ y ∨ y + j.p ≤ x) := by
    rcases le_total (i.r + i.p) (j.r + j.p) with h | h
    · exact ⟨i.r, j.r + j.p, le_rfl, by linarith, by linarith, by linarith, .inl h⟩
    · exact ⟨i.r + i.p, j.r, by linarith, by linarith, le_rfl, by linarith, .inr h⟩
  let q : Fin m := ⟨k, hk⟩
  have hp : Feasible [i,j] [book i q x, book j q y] := by
    refine ⟨rfl, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact ⟨ix, xd⟩
      · rw [List.mem_singleton.mp h]
        exact ⟨jy, yd⟩
    · simp [book, Compatible, separate]
  obtain ⟨hf', hi'⟩ := join_machine hf hi hp (by
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨⟨q,x⟩, rfl, rfl, ri.trans ix, xd.trans ui⟩
    · rw [List.mem_singleton.mp h]
      exact ⟨⟨q,y⟩, rfl, rfl, rj.trans jy, yd.trans uj⟩)
  refine ⟨_, hf', hi', ?_⟩
  rw [append_load]
  apply add_le_add_right
  simp [load, book, value]
  linarith

end AdmissionClaim

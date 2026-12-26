import BSteady

/-! Exact bisection. A zero signal collapses both endpoints. -/
noncomputable section
namespace Card
variable {m : Market} {h l x : ℝ} {N : ℕ} {signal : Fn}

def Signs (signal : Fn) (x : ℝ) : Prop :=
  ∀ u, Interior u → (signal u ≤ 0 ↔ u ≤ x) ∧ (0 ≤ signal u ↔ x ≤ u)

def brackets (signal : Fn) : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | n+1 =>
    let q := brackets signal n
    let x := (q.1+q.2)/2
    (if signal x ≤ 0 then x else q.1, if 0 ≤ signal x then x else q.2)

lemma halving : ∀ n : ℕ, 1/(2:ℝ)^(n+1) = (1/2^n)/2 := by
  intro n
  rw [pow_succ,div_div]

lemma Signs.converge (S : Signs signal x) (hx : Interior x) : Converges signal x := by
  refine ⟨⟨fun n => (brackets signal n).1,fun n => (brackets signal n).2,rfl,rfl,
    fun _ => ⟨rfl,rfl⟩⟩,?_⟩
  intro lo hi run n
  suffices ∀ i, 0 ≤ lo i ∧ hi i ≤ 1 ∧ lo i ≤ x ∧ x ≤ hi i ∧
      hi i - lo i ≤ 1/(2:ℝ)^i from (this n).2.2
  intro i
  induction i with
  | zero =>
    rw [run.1,run.2.1]
    exact ⟨le_rfl,le_rfl,hx.1.le,hx.2.le,by simp⟩
  | succ i ih =>
    let y := (lo i + hi i)/2
    have hy : Interior y := by
      unfold Interior y
      constructor <;> linarith [hx.1,hx.2]
    obtain ⟨le,ge⟩ := S y hy
    change (signal ((lo i + hi i)/2) ≤ 0 ↔ (lo i + hi i)/2 ≤ x) at le
    change (0 ≤ signal ((lo i + hi i)/2) ↔ x ≤ (lo i + hi i)/2) at ge
    rw [(run.2.2 i).1,(run.2.2 i).2,halving]
    simp only [le,ge]
    split <;> split <;> exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma Root.bisect (R : Root m h N x)
    (test : ∀ l, Interior l → ∃ f r, Shot m l f r ∧ signal l = f r - (1-m.b*m.p*l)) :
    Converges signal x := by
  refine Signs.converge ?_ R.int
  intro l hl
  obtain ⟨f,r,H,eq⟩ := test l hl
  obtain ⟨_,neg,zero⟩ := R.signal hl H
  rw [eq,sub_nonpos,sub_nonneg]
  exact ⟨by rw [le_iff_lt_or_eq,neg,zero,← le_iff_lt_or_eq],by rw [← not_lt,neg,not_lt]⟩

theorem exact_search : ExactClaim := by
  intro m
  obtain ⟨h,hh⟩ := safe_exists m
  obtain ⟨N,hw⟩ := horizon_exists m
  obtain ⟨x,R⟩ := root_exists m hh hw
  obtain ⟨r,H⟩ := R.steady
  refine ⟨x,R.int,fun _ hc => optimal hc H.law R.int
    (fun _ ht => H.all_equal ht.le) H.top,?_,?_,?_,fun _ test => R.bisect test⟩
  · exact ⟨_,H.law,fun _ ht => H.all_system ht,⟨r,fun t rt => (H.flat t rt).trans H.target⟩,
      fun _ _ hc ht => EqualAt.bill H.law (fun _ p => H.all_equal p.le) hc ht⟩
  · intro l hl
    obtain ⟨t,Q⟩ := (path_spec m hh.1 hl.unit).land hh hl.unit hl.1 hw
    exact ⟨_,t,Q.shot⟩
  · exact fun _ hl _ _ J => R.signal hl J

#print axioms exact_search

end Card

import Bounds

/-! Deterministic witnesses and a finite-state certificate. -/
noncomputable section
namespace EV
variable {g : Bool}

structure Rule (g : Bool) where
  act : State → ℕ → ℕ → Move
  valid : ∀ s r p, legal g s (act s r p)

def Rule.policy (D : Rule g) : Policy g :=
  fun _ s r p =>
    { support := {D.act s r p}
      weight := fun _ => 1
      pos := fun _ _ => zero_le_one
      valid := by
        intro a ha
        rw [Finset.mem_singleton.mp ha]
        exact D.valid s r p
      mass := by simp }

def Rule.after (D : Rule g) (s : State) (r p : ℕ) : State := step s r (D.act s r p)

def Rule.term (D : Rule g) (f : Fee) (V : State → ℝ) (s : State) (r p : ℕ) : ℝ :=
  f s p (D.act s r p) + V (D.after s r p)

def start : State := ⟨1,0⟩

structure Cert (D : Rule g) (I : State → Prop) (f : Fee) (V : State → ℝ) (d : ℝ) : Prop where
  init : I start
  closed : ∀ s, I s → ∀ r p : ℕ, (r = 0 ∨ r = 1) → (p = 1 ∨ p = 3) → I (D.after s r p)
  pos : ∀ s, I s → 0 ≤ V s
  mean : ∀ s, I s → D.term f V s 0 1 + D.term f V s 0 3 +
    D.term f V s 1 1 + D.term f V s 1 3 ≤ 4 * (d + V s)

variable {D : Rule g} {I : State → Prop} {f : Fee} {U : State → ℝ} {d : ℝ}

lemma Cert.one (h : Cert D I f U d)
    (n : ℕ) (ih : ∀ l s, I s →
      future D.policy f n l s ≤ n * d + U s)
    (l : History) (s : State) (hs : I s)
    (r p : ℕ) (hr : r = 0 ∨ r = 1) (hp : p = 1 ∨ p = 3) :
    period D.policy f (future D.policy f n) l s r p ≤ n * d + D.term f U s r p := by
  have hh := ih ((s,r,p,D.act s r p)::l) _ (h.closed s hs r p hr hp)
  simp only [period,Rule.policy,Finset.sum_singleton,one_mul,Rule.term,Rule.after] at hh ⊢
  linarith only [hh]

lemma Cert.bound (h : Cert D I f U d) (n : ℕ) : ∀ l s, I s →
    future D.policy f n l s ≤ n * d + U s := by
  induction n with
  | zero =>
    intro l s hs
    simpa [future] using h.pos s hs
  | succ n ih =>
    intro l s hs
    have e := h.one n ih l s hs
    simp only [future,Nat.cast_succ]
    linarith only [h.mean s hs, e 0 1 (by decide) (by decide),
      e 0 3 (by decide) (by decide), e 1 1 (by decide) (by decide), e 1 3 (by decide) (by decide)]

lemma Cert.achieves (h : Cert D I f U d) (hd : 0 ≤ d)
    (c : ℝ) (hc : 0 ≤ c) (h0 : D.term f U start 0 1 ≤ c) : cap D.policy f d := by
  apply cap_of_bound (C := c)
  intro n
  cases n with
  | zero => simpa [amount] using hc
  | succ n =>
    change period D.policy f (future D.policy f n) [] start 0 1 ≤ ((n+1 : ℕ) : ℝ) * d + c
    rw [Nat.cast_succ]
    linarith only [h.one n (h.bound n) [] start h.init 0 1 (by decide) (by decide),hd,h0]

def full : Rule false where
  act s r p := ⟨min s.q 1,if s.q ≠ 0 ∧ (p = 3 ∨ r = 1) then s.b else 0⟩
  valid := by
    intro s r p
    refine ⟨by dsimp; omega,?_,by simp⟩
    dsimp
    split <;> omega

def serve (s : State) (r p : ℕ) :=
  if s.q = 1 ∧ s.b = 0 ∧ p = 3 ∧ r = 1 then 0 else min s.q 2

def forced : Rule true where
  act s r p := ⟨serve s r p,min (serve s r p) s.b⟩
  valid := by
    intro s r p
    refine ⟨?_, min_le_right _ _, fun _ => rfl⟩
    unfold serve
    split
    · exact Nat.zero_le _
    · exact le_rfl

def R (s : State) := s = start ∨ s = ⟨1,1⟩
def T (s : State) := R s ∨ s = ⟨2,1⟩

lemma full_closed (s : State) (hs : R s) (r p : ℕ) (hr : r = 0 ∨ r = 1) (hp : p = 1 ∨ p = 3) :
    R (full.after s r p) := by
  rcases hs with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hp with rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl

lemma forced_closed (s : State) (hs : T s) (r p : ℕ) (hr : r = 0 ∨ r = 1) (hp : p = 1 ∨ p = 3) :
    T (forced.after s r p) := by
  rcases hs with (rfl | rfl) | rfl <;> rcases hr with rfl | rfl <;> rcases hp with rfl | rfl <;>
    first | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inr rfl) | exact Or.inr rfl

end EV

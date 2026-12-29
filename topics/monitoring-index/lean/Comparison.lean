import Service

noncomputable section
namespace Monitor

def Small (p g : ℝ) (h : Vec) :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ g ∧ g ≤ 1 ∧
  -1 ≤ h.x ∧ h.x ≤ 1 ∧ -1 ≤ h.y ∧ h.y ≤ 1 ∧ -1 ≤ h.z ∧ h.z ≤ 1

variable {p g : ℝ} {h : Vec}

lemma dot_bounds (sm : Small p g h) {b : Vec} (ok : Valid b) :
    -1 ≤ dot b h ∧ dot b h ≤ 1 := by
  obtain ⟨_,_,_,_,a,b',c,d,e,f⟩ := sm
  obtain ⟨x,y,z,s⟩ := ok
  unfold dot
  constructor
  · linarith only [s,mul_le_mul_of_nonneg_left a x,mul_le_mul_of_nonneg_left c y,
      mul_le_mul_of_nonneg_left e z]
  · linarith only [s,mul_le_mul_of_nonneg_left b' x,mul_le_mul_of_nonneg_left d y,
      mul_le_mul_of_nonneg_left f z]

lemma lo_init (sm : Small p g h) (π : Policy) (n : ℕ) (b : Vec) (ok : Valid b) :
    -((n : ℝ) + 3) + lower p g h π n b ≤ 0 := by
  induction n generalizing b with
  | zero =>
    rw [lower,stop,Nat.cast_zero]
    linarith [(bounds ok).2,(dot_bounds sm ok).2,sm.2.1,sm.2.2.1]
  | succ n ih =>
    have hh := ih _ (advance_ok ok)
    simp only [lower,Nat.cast_succ]
    split <;> linarith [(bounds ok).2,(dot_bounds sm ok).2,sm.2.1,sm.2.2.1,
      Nat.cast_nonneg (α := ℝ) n]

def LowerTest (p r : ℝ) (k : Vec) (a : Bool) :=
  ∀ π : Policy, π focus ≠ a →
    k.x ≤ lower p r k π 4 A ∧ k.y ≤ lower p r k π 4 B ∧ k.z ≤ lower p r k π 4 C

lemma hi_init (sm : Small p g h) (π : Policy) (n : ℕ) (b : Vec) (ok : Valid b) :
    0 ≤ (n : ℝ) + 2 + lower p g h π n b := by
  induction n generalizing b with
  | zero =>
    rw [lower,stop,Nat.cast_zero]
    linarith [(bounds ok).1,(dot_bounds sm ok).1,sm.1,sm.2.2.2.1]
  | succ n ih =>
    have hh := ih _ (advance_ok ok)
    simp only [lower,Nat.cast_succ]
    split <;> linarith [(bounds ok).1,(dot_bounds sm ok).1,sm.1,sm.2.2.2.1,
      Nat.cast_nonneg (α := ℝ) n]

/-- An observation occurs in the next n+1 slots. -/
def ready (π : Policy) : ℕ → Vec → Prop
  | 0 => fun b => π b = true
  | n+1 => fun b => π b = true ∨ ready π n (advance b)

lemma stable {π : Policy} (n : ℕ) (b : Vec) (hr : ready π n b) :
    lower p g h π n b = lower p g h π (n+1) b := by
  induction n generalizing b with
  | zero =>
    change π b = true at hr
    simp [lower,hr,stop]
  | succ n ih =>
    simp only [lower]
    rcases hr with he | hx
    · simp [he]
    · rw [ih _ hx]
      rfl

lemma exact_bell {π : Policy} (b : Vec) (hr : ready π 3 b) :
    bell p h (lower p g h π 3) π b = g + lower p g h π 3 b := by
  have e := stable (p := p) (g := g) (h := h) 3 b hr
  suffices hh : bell p h (lower p g h π 3) π b = g + lower p g h π 4 b by
    exact hh.trans (congrArg (g + ·) e.symm)
  change bell p h (lower p g h π 3) π b =
    g + (H b - g + (if π b then p + dot b h else lower p g h π 3 (advance b)))
  unfold bell
  ring

lemma active_regular (π : Policy)
    (mid : ∀ w : Vec, 1/4 < w.x → w.x < 3/4 → π w = true) : Regular π := by
  intro b hb he
  have hx := congrArg Vec.x he
  have hy := congrArg Vec.y he
  norm_num [advance,A,B,C] at hx hy
  have hs := hb.2.2.2
  refine ⟨1/10,by norm_num,?_⟩
  intro w _ h _ _
  obtain ⟨lo,up⟩ := abs_lt.mp h
  rw [mid w (by linarith) (by linarith),mid b (by linarith) (by linarith)]

def Exact (p g : ℝ) (h : Vec) (π : Policy) : Prop :=
  lower p g h π 3 A = h.x ∧ lower p g h π 3 B = h.y ∧ lower p g h π 3 C = h.z

lemma converges {π : Policy} (sm : Small p g h) (eq : Exact p g h π)
    (rd : ∀ b, ready π 3 b) (b : Vec) (ok : Valid b) : Average p π b g := by
  obtain ⟨ha,hb,hc⟩ := eq
  constructor
  · exact cap_of_growth (fun n =>
      upper_growth (hi_init sm π 3) ha.le hb.le hc.le
        (fun x _ => (exact_bell x (rd x)).le) n b ok)
  · intro ε he
    obtain ⟨N,hN⟩ := small (6 - lower p g h π 3 b) he
    refine ⟨N,fun n hn => ?_⟩
    have e := lower_growth (lo_init sm π 3) ha.ge hb.ge hc.ge
      (fun x _ => (exact_bell x (rd x)).ge) n b ok
    norm_num at e
    linarith only [e,hN n hn]

lemma certify {r : ℝ} {k : Vec} {a : Bool} {f : Policy}
    (sm : Small p g h) (sl : Small p r k) (gap : g < r)
    (reg : Regular f) (rd : ∀ b, ready f 3 b) (up : Exact p g h f)
    (low : LowerTest p r k a) (dr : Tail r k) : Forces p a := by
  refine ⟨f,reg,g,converges sm up rd,?_⟩
  intro π b ok cp
  by_contra hπ
  obtain ⟨u,v,w⟩ := low π hπ
  exact exclude gap cp (fun n =>
    lower_growth (lo_init sl π 4) u v w (lower_bell dr) n b ok)

end Monitor

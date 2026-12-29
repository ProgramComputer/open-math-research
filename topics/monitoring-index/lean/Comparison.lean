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

lemma hi_init (sm : Small p g h) (n : ℕ) (b : Vec) (ok : Valid b) :
    0 ≤ (n : ℝ) + 2 + upper p g h n b := by
  induction n generalizing b with
  | zero =>
    rw [upper,stop,Nat.cast_zero]
    linarith [(bounds ok).1,(dot_bounds sm ok).1,sm.1,sm.2.2.2.1]
  | succ n ih =>
    have hh := ih _ (advance_ok ok)
    rw [upper,Nat.cast_succ,min_def]
    split <;> linarith [(bounds ok).1,(dot_bounds sm ok).1,sm.1,sm.2.2.2.1,
      Nat.cast_nonneg (α := ℝ) n]

lemma lo_init (sm : Small p g h) (π : Policy) (n : ℕ) (b : Vec) (ok : Valid b) :
    -((n : ℝ) + 3) + lower p g h π n b ≤ 0 := by
  induction n generalizing b with
  | zero =>
    rw [lower,stop,Nat.cast_zero]
    linarith [(bounds ok).2,(dot_bounds sm ok).2,sm.2.1,sm.2.2.1]
  | succ n ih =>
    have hh := ih _ (advance_ok ok)
    rw [lower,Nat.cast_succ]
    split <;> linarith [(bounds ok).2,(dot_bounds sm ok).2,sm.2.1,sm.2.2.1,
      Nat.cast_nonneg (α := ℝ) n]

def UpperTest (p g : ℝ) (h : Vec) :=
  upper p g h 4 A ≤ h.x ∧ upper p g h 4 B ≤ h.y ∧ upper p g h 4 C ≤ h.z

def LowerTest (p r : ℝ) (k : Vec) (a : Bool) :=
  ∀ π : Policy, π focus ≠ a →
    k.x ≤ lower p r k π 4 A ∧ k.y ≤ lower p r k π 4 B ∧ k.z ≤ lower p r k π 4 C

lemma certify {r : ℝ} {k : Vec} {a : Bool}
    (sm : Small p g h) (sl : Small p r k) (gap : g < r)
    (up : UpperTest p g h) (low : LowerTest p r k a) (dr : Tail r k) : Forces p a := by
  refine ⟨choose p g h,g,?_,?_⟩
  · intro b ok
    exact cap_of_growth (fun n =>
      upper_growth (hi_init sm 4) up.1 up.2.1 up.2.2 (fun x _ => upper_bell x) n b ok)
  · intro π b ok cp
    by_contra hπ
    obtain ⟨u,v,w⟩ := low π hπ
    exact exclude gap cp (fun n =>
      lower_growth (lo_init sl π 4) u v w (lower_bell dr) n b ok)

end Monitor

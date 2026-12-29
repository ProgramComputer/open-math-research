import Costs

/-! Stop at the first observation or after four passive steps.
The two comparisons use different terminal prices. -/
noncomputable section
namespace Monitor

def stop (p g : ℝ) (h b : Vec) := H b - g + (p + dot b h)

def upper (p g : ℝ) (h : Vec) : ℕ → Vec → ℝ
  | 0 => stop p g h
  | n+1 => fun b => H b - g + min (p + dot b h) (upper p g h n (advance b))

def lower (p g : ℝ) (h : Vec) (π : Policy) : ℕ → Vec → ℝ
  | 0 => stop p g h
  | n+1 => fun b => H b - g + if π b then p + dot b h else lower p g h π n (advance b)

def choose (p g : ℝ) (h b : Vec) : Bool :=
  decide (p + dot b h ≤ upper p g h 4 (advance b))

variable {p g : ℝ} {h : Vec} {π : Policy}

lemma shorter (n : ℕ) (b : Vec) : upper p g h (n+1) b ≤ upper p g h n b := by
  induction n generalizing b with
  | zero =>
    simp only [upper,stop]
    exact add_le_add_right (min_le_left _ _) _
  | succ n ih =>
    rw [upper,upper p g h (n+1) b]
    exact add_le_add_right (min_le_min le_rfl (ih (advance b))) _

lemma upper_bell (b : Vec) :
    bell p h (upper p g h 4) (choose p g h) b ≤ g + upper p g h 4 b := by
  have e : bell p h (upper p g h 4) (choose p g h) b =
      g + upper p g h 5 b := by
    rw [upper]
    simp only [bell,choose,decide_eq_true_eq,min_def]
    split <;> ring
  rw [e]
  exact add_le_add_right (shorter 4 b) _

def path : ℕ → Vec → Vec
  | 0 => id
  | n+1 => fun b => path n (advance b)

/-- If delaying from the last state costs extra, forcing the fifth observation
is cheaper than allowing one more step of the prescribed policy. -/
lemma longer (n : ℕ) (b : Vec) (hd : 0 ≤ drift g h (path n b)) :
    lower p g h π n b ≤ lower p g h π (n+1) b := by
  induction n generalizing b with
  | zero =>
    simp only [path,id_eq,drift] at hd
    simp only [lower,stop]
    split
    · exact le_rfl
    · linarith only [hd]
  | succ n ih =>
    rw [lower p g h π (n+1) b,lower p g h π (n+1+1) b]
    split
    · exact le_rfl
    · exact add_le_add_right (ih _ hd) _

def Tail (g : ℝ) (h : Vec) : Prop :=
  0 ≤ drift g h (row4 A) ∧ 0 ≤ drift g h (row4 B) ∧ 0 ≤ drift g h (row4 C)

lemma lower_bell (ht : Tail g h) (b : Vec) (ok : Valid b) :
    g + lower p g h π 4 b ≤ bell p h (lower p g h π 4) π b := by
  have hd : 0 ≤ drift g h (path 4 b) := tail_test ht.1 ht.2.1 ht.2.2 ok
  have hh := longer (p := p) (π := π) 4 b hd
  rw [lower p g h π 5 b] at hh
  unfold bell
  linarith only [hh]

end Monitor

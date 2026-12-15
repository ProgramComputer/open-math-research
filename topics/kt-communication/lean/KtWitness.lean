import KtNetwork

/-! An oblivious stream. The split takes place in round n+1 and the
piecewise affine losses in round n+2. The comparator is the origin. -/
namespace Split
noncomputable section

/-- Only these properties of the potential enter the construction. -/
structure Rules (F : K) : Prop where
  one : F 0 0 = 1
  pos (t : ℕ) {x : ℝ} : 0 ≤ x → x ≤ t → 0 < F t x
  mono (t : ℕ) {x y : ℝ} : 0 ≤ x → x ≤ y → y ≤ t → F t x ≤ F t y
  shift (n k : ℕ) {d : ℝ} : 0 ≤ d → d ≤ 1/2 →
    (1 - n*d) * F (n+k) ((n:ℝ)-k) ≤ F (n+k) ((n:ℝ)-k-d)
  up (t : ℕ) (x : ℝ) : 0 ≤ x → x ≤ t →
    F (t+1) (x+1) = F t x + x * F t x / (t+1:ℝ)
  down (t : ℕ) (x : ℝ) : 0 ≤ x → x ≤ t →
    F (t+1) (x-1) = F t x - x * F t x / (t+1:ℝ)

def signal (n : ℕ) (d : ℝ) : Feedback := fun i =>
  if i < n then symm (-1) 0
  else if i = n then symm (-(1-d^2)) (-d)
  else if i = n+1 then symm (-1) 0
  else symm 1 0

def attack (n : ℕ) (d X : ℝ) : Stream := fun i =>
  if i < n then (line (-1) 0, line (-1) 0)
  else if i = n then (line (-(1-d^2)) (-d), line (-(1-d^2)) d)
  else if i = n+1 then (kink X (-1), kink X 1)
  else (line 1 0, line 1 0)

def magnitude (x y : ℝ) := length (x,y)
def share (F : K) (t : ℕ) (x y : ℝ) := F t (magnitude x y) / (t+1 : ℝ)
def damp (q : ℕ → ℕ) (i : ℕ) := (1/2 : ℝ) ^ q i

lemma damp_bounds (q : ℕ → ℕ) (i : ℕ) : 0 < damp q i ∧ damp q i ≤ 1 :=
  ⟨by unfold damp; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

lemma mag_low (x y : ℝ) : x ≤ magnitude x y := by
  unfold magnitude length
  dsimp
  exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

lemma mag_zero {x : ℝ} (h : 0 ≤ x) : magnitude x 0 = x := by
  simp [magnitude, length, Real.sqrt_sq h]

lemma mirror {F : K} {q : ℕ → ℕ} {g : Feedback} {i : ℕ} {x y : ℝ}
    (hs : state q g i = symm x y) :
    play F q g i = symm (x * share F i x y) (y * share F i x y) := by
  simp only [play, hs, bet, symm, share, magnitude, length, neg_sq]
  congr 2 <;> ring

lemma symm_sub (x y a b : ℝ) :
    symm x y - symm a b = symm (x-a) (y-b) := by
  simp [symm, sub_eq_add_neg, add_comm]

end
end Split

import Duration

noncomputable section
namespace ECT
open Kind
variable {n : ℕ} {a b c v : Slot} {T : ℝ} {j : Kind}

def wanted (n : ℕ) : Kind → ℕ
  | A => 21*n
  | B => 17*n
  | C => 25*n

def first (n : ℕ) (t : ℝ) : Kind → ℝ
  | A => t
  | B => t + 42*n - 1
  | C => t + 76*n - 2

def last (n : ℕ) (t : ℝ) : Kind → ℝ
  | A => t + 42*n - 1
  | B => t + 76*n - 2
  | C => t + 126*n - 3

structure Exact (n : ℕ) (t : ℝ) (j : Kind) (v : Slot) : Prop where
  valid : v.valid n
  start : v.start = first n t j
  width : v.width = wanted n j
  finish : v.finish n j = last n t j

lemma load_eq (n : ℕ) (j : Kind) : load n j = (wanted n j : ℝ)^2 := by
  cases j <;> simp [load, wanted]

lemma last_eq (n : ℕ) (T : ℝ) (j : Kind) :
    last n T j = first n T j + 2 * (wanted n j : ℝ) - 1 := by
  cases j <;> simp only [first, last, wanted, Nat.cast_mul, Nat.cast_ofNat] <;> ring

lemma onTime (hv : v.valid n) (h : first n T j ≤ v.start)
    (hf : v.finish n j ≤ last n T j) : Exact n T j v := by
  obtain ⟨low,eqn⟩ := fastest hv (load_eq n j)
  have := last_eq n T j
  exact ⟨hv, by linarith, eqn (by linarith), by linarith⟩

lemma afterA (hn : 0 < n) (ha : Exact n T A a)
    (hv : v.valid n) (ht : T ≤ v.start) (h : Apart n A a j v)
    (hf : v.finish n j ≤ last n T j) : last n T A ≤ v.start := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  by_contra! he
  have hov := capacity ha.valid hv h (by rw [ha.finish]; exact he)
    (by rw [ha.start]; exact ht.trans_lt (progress hn hv j))
  rw [ha.width, wanted, Nat.cast_mul, Nat.cast_ofNat] at hov
  have hc : v.width ≤ 4 * (n:ℝ) := by linarith
  have hs := sq_pos_of_pos hp
  cases j
  · have hb := (fastest hv (load_eq n A)).1
    simp only [last, wanted, Nat.cast_mul, Nat.cast_ofNat] at hf hb
    have hw := onTime hv (show first n T A ≤ v.start from ht) hf
    rw [hw.width, wanted, Nat.cast_mul, Nat.cast_ofNat] at hc
    linarith
  · have hslow := tooSlow (j := B) hv hc (show 2*(4*(n:ℝ)) ≤ 76*n by linarith)
      (by simp only [load]; nlinarith)
    simp only [last] at hf
    linarith
  · have hslow := tooSlow (j := C) hv hc (show 2*(4*(n:ℝ)) ≤ 126*n by linarith)
      (by simp only [load]; nlinarith)
    simp only [last] at hf
    linarith

lemma afterB (hn : 0 < n) (hb : Exact n T B b)
    (hv : v.valid n) (ht : last n T A ≤ v.start) (h : Apart n B b C v)
    (hf : v.finish n C ≤ last n T C) : last n T B ≤ v.start := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  by_contra! he
  have hov := capacity hb.valid hv h (by rw [hb.finish]; exact he)
    (by rw [hb.start]; exact ht.trans_lt (progress hn hv C))
  rw [hb.width, wanted, Nat.cast_mul, Nat.cast_ofNat] at hov
  have hc : v.width ≤ 8 * (n:ℝ) := by linarith
  have hs := sq_pos_of_pos hp
  have hslow := tooSlow (j := C) hv hc (show 2*(8*(n:ℝ)) ≤ 84*n by linarith)
    (by simp only [load]; nlinarith)
  simp only [last] at hf ht
  linarith

/-- The first two gaps cannot accommodate even the smallest future job. -/
lemma barrier (hn : 0 < n) (ha : Exact n T A a) (hb : Exact n T B b)
    (hc : Exact n T C c) (hv : v.valid n) (ht : T ≤ v.start)
    (ua : Apart n A a j v) (ub : Apart n B b j v) (uc : Apart n C c j v) :
    last n T C ≤ v.start := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := sq_pos_of_pos hp
  by_contra! he
  have hf : v.finish n j ≤ last n T B := by
    by_contra! hh
    have cap := capacity hc.valid hv uc (by rw [hc.finish]; exact he)
      (by rw [hc.start]; exact hh)
    rw [hc.width, wanted, Nat.cast_mul, Nat.cast_ofNat] at cap
    linarith [width_pos hv]
  have hbnd : (17*(n:ℝ))^2 ≤ load n j := by
    cases j <;> simp only [load] <;> nlinarith
  by_cases hg : v.start < last n T A
  · have cap := capacity ha.valid hv ua (by rw [ha.finish]; exact hg)
      (by rw [ha.start]; exact ht.trans_lt (progress hn hv j))
    rw [ha.width, wanted, Nat.cast_mul, Nat.cast_ofNat] at cap
    have slow := tooSlow (j := j) hv (show v.width ≤ 4*(n:ℝ) by linarith)
      (show 2*(4*(n:ℝ)) ≤ 76*n by linarith) (by nlinarith)
    simp only [last] at hf
    linarith
  · have hl := (le_of_not_gt hg).trans_lt (progress hn hv j)
    have cap := capacity hb.valid hv ub
      (by rw [hb.finish]; exact (progress hn hv j).trans_le hf)
      (by rw [hb.start]; exact hl)
    rw [hb.width, wanted, Nat.cast_mul, Nat.cast_ofNat] at cap
    have slow := tooSlow (j := j) hv (show v.width ≤ 8*(n:ℝ) by linarith)
      (show 2*(8*(n:ℝ)) ≤ 34*n by linarith) (by nlinarith)
    simp only [last] at hf hg
    linarith

end ECT
end

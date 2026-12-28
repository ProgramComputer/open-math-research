import BJoint

/-!
The excess number of live arms above the budget can only grow by
recoveries. If all live labels are B, it disappears on the next step
except for those recoveries. Account separately for the one-step delay.
-/
noncomputable section
namespace Bandit
open State
set_option maxHeartbeats 1000000

lemma binary_miss (s : Config) : noneA s = 0 ∨ noneA s = 1 := by
  induction s with
  | nil => exact Or.inr rfl
  | cons x xs ih => cases x <;> simp [noneA, miss, ih]

lemma count_live (s : Config) (a : Action) (y : Config)
    (ha : s.length = a.length) (hy : y.length = s.length) :
    0 ≤ returned s a y ∧ live y ≤ live s + returned s a y ∧
      (noneA s = 1 → live y ≤ pulls a + returned s a y) := by
  induction s generalizing a y with
  | nil =>
    have : y = [] := List.length_eq_zero_iff.mp hy
    have : a = [] := List.length_eq_zero_iff.mp ha.symm
    subst a y
    simp [returned, live, pulls]
  | cons x xs ih =>
    cases a with
    | nil => simp at ha
    | cons b bs =>
      cases y with
      | nil => simp at hy
      | cons z zs =>
        obtain ⟨lo, up, buy⟩ := ih bs zs (Nat.succ.inj ha) (Nat.succ.inj hy)
        have h0 : 0 ≤ extra x b z := by cases x <;> cases b <;> cases z <;> simp [extra, reward]
        have h1 : reward z ≤ reward x + extra x b z := by
          cases x <;> cases b <;> cases z <;> norm_num [extra, reward]
        refine ⟨add_nonneg h0 lo, ?_, ?_⟩
        · simp only [returned, live]
          linarith
        · intro hem
          have hm : miss x = 1 ∧ noneA xs = 1 := by
            cases x <;> simp [noneA, miss] at hem ⊢ <;> assumption
          have h2 : reward z ≤ (if b then 1 else 0) + extra x b z := by
            have hh := hm.1
            cases x <;> cases b <;> cases z <;> norm_num [miss, extra, reward] at *
          simp only [returned, pulls, live]
          linarith [buy hm.2]

def excess (n : ℕ) (s : Config) := max (live s - n / (2 : ℝ)) 0

def carry (n : ℕ) (s : Config) := (1 - noneA s) * excess n s

def potential (n : ℕ) (p : ℝ) (s : Config) := excess n s + carry n s / p

lemma carry_pos (n : ℕ) (s : Config) : 0 ≤ carry n s := by
  rcases binary_miss s with h | h <;> simp [carry, h, excess]

lemma potential_pos (n : ℕ) {p : ℝ} (hp : 0 < p) (s : Config) :
    0 ≤ potential n p s :=
  add_nonneg (le_max_right _ _) (div_nonneg (carry_pos n s) hp.le)

lemma one_step {n : ℕ} {p : ℝ} (hp : 0 < p) (s : Config) (a : Action)
    (ha : s.length = a.length) (cost : pulls a ≤ (n : ℝ)/2)
    (y : Config) (hy : y.length = s.length) :
    potential n p y ≤
      (carry n s + carry n s / p) + (-(carry n s / p)) * noneA y +
      (1 + 1 / p) * returned s a y := by
  obtain ⟨lo, up, buy⟩ := count_live s a y ha hy
  have h : excess n y ≤ carry n s + returned s a y := by
    refine max_le ?_ (add_nonneg (carry_pos n s) lo)
    rcases binary_miss s with hs | hs
    · simp only [carry, hs, sub_zero, one_mul]
      exact le_trans (by linarith : live y - (n : ℝ) / 2 ≤
        live s - (n : ℝ) / 2 + returned s a y) (add_le_add_left (le_max_left _ _) _)
    · simp only [carry, hs, sub_self, zero_mul]
      linarith [buy hs]
  have he := div_le_div_of_nonneg_right h hp.le
  have hr := div_nonneg lo hp.le
  rcases binary_miss y with hy' | hy' <;>
    simp only [potential, carry, hy', sub_zero, one_mul, sub_self, zero_mul] at * <;>
    simp only [div_eq_mul_inv] at * <;> linarith

lemma drift {δ p : ℝ} {n : ℕ} (hv : Valid δ) (hd : 0 < δ) (hu : δ ≤ 1/2)
    (hp : 0 < p) (he : p = (1/2 : ℝ)^n) (budget : (1 + 1/p) * δ ≤ 1/16)
    (s : Config) (a : Action) (hs : s.length = n) (ha : a.length = n)
    (cost : pulls a ≤ (n : ℝ)/2) :
    live s + joint δ s a (potential n p) ≤ 9/16 * n + potential n p s := by
  have len := hs.trans ha.symm
  have h := jmono hv len (one_step hp s a len cost)
  rw [jadd, jadd, jconst hv len, jscale, jscale] at h
  have hm : p ≤ joint δ s a noneA := by rw [he, ← hs]; exact jmiss hu len
  have pay := mul_le_mul_of_nonneg_left hm (div_nonneg (carry_pos n s) hp.le)
  rw [div_mul_cancel₀ _ hp.ne'] at pay
  have hr := jreturned hv hd len
  rw [hs] at hr
  have bound := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1 + 1/p)
  have use := mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have exc : live s - (n : ℝ)/2 ≤ excess n s := le_max_left _ _
  unfold potential at *
  linarith only [h, pay, bound, use, exc]

end Bandit

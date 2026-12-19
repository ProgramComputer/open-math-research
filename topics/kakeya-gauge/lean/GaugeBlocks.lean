import GaugeDefs

/-! Distinct spatial windows are assigned disjoint intervals in one infinite digit sequence. -/

noncomputable section
namespace Needle

def count (n r : ℕ) : ℕ := 2^(n^2 + r)
def depth (m j : ℕ) : ℕ := 3^(m + j)

private theorem disjoint_pow {b x y s t : ℕ} (hb : 2 ≤ b)
    (hs : b^x + s < b^(x+1)) (ht : b^y + t < b^(y+1))
    (he : b^x + s = b^y + t) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := Nat.pow_le_pow_right (by omega : 0 < b) (show x+1 ≤ y by omega)
    omega
  · assumption
  · have := Nat.pow_le_pow_right (by omega : 0 < b) (show y+1 ≤ x by omega)
    omega

private theorem slots {n n' r r' j j' i i' : ℕ}
    (hr : r < n) (hr' : r' < n')
    (hj : j < count n r) (hj' : j' < count n' r')
    (hi : i < 2 * depth (count n r) j) (hi' : i' < 2 * depth (count n' r') j')
    (he : depth (count n r) j + i = depth (count n' r') j' + i') :
    n = n' ∧ r = r' ∧ j = j' ∧ i = i' := by
  unfold depth at hi hi' he
  have hm := disjoint_pow (by decide : 2 ≤ 3) (by rw [pow_succ]; omega)
    (by rw [pow_succ]; omega) he
  unfold count at hm hj hj'
  have hq := disjoint_pow (by decide : 2 ≤ 2) (by rw [pow_succ 2 _]; omega)
    (by rw [pow_succ 2 _]; omega) hm
  have hn : n = n' := by
    rcases lt_trichotomy n n' with h | h | h
    · nlinarith
    · assumption
    · nlinarith
  subst n'
  have : r = r' := by omega
  subst r'
  have : j = j' := by omega
  subst j'
  exact ⟨rfl, rfl, rfl, by omega⟩

def left (n r j : ℕ) : ℝ :=
  (r : ℝ) * (1 / n) + j * ((1 / n) / count n r)

def step (n r j : ℕ) : ℝ :=
  (1 / (n : ℝ)) / count n r / depth (count n r) j

def Aimed (t : ℕ → ℝ) : Prop :=
  ∀ n r j i : ℕ, r < n → j < count n r → i < 2 * depth (count n r) j →
    t (depth (count n r) j + i) = left n r j + i * step n r j

private theorem aim_bound {n r j i : ℕ}
    (hr : r < n) (hj : j < count n r) (hi : i < 2 * depth (count n r) j) :
    |left n r j + i * step n r j| ≤ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : (0 : ℝ) < count n r := by unfold count; positivity
  have hd : (0 : ℝ) < depth (count n r) j := by unfold depth; positivity
  have hr' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
  have hj' : (j : ℝ) + 1 ≤ count n r := by exact_mod_cast hj
  have hi' : (i : ℝ) ≤ 2 * depth (count n r) j := by exact_mod_cast hi.le
  unfold left step
  rw [abs_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_right hr' hm.le
  have h'' := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) hm.le
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right
    (show (r : ℝ) * count n r + j + 2 ≤ 2 * n * (count n r : ℝ) by nlinarith) hd.le]

theorem schedule : ∃ t : ℕ → ℝ, (∀ i, |t i| ≤ 2) ∧ Aimed t := by
  let P := fun (k : ℕ) (x : ℝ) => ∀ n r j i : ℕ, r < n → j < count n r →
    i < 2 * depth (count n r) j → depth (count n r) j + i = k →
    x = left n r j + i * step n r j
  have exists_at (k : ℕ) : ∃ x, |x| ≤ (2 : ℝ) ∧ P k x := by
    by_cases h : ∃ n r j i : ℕ, r < n ∧ j < count n r ∧
        i < 2 * depth (count n r) j ∧ depth (count n r) j + i = k
    · obtain ⟨n, r, j, i, hr, hj, hi, he⟩ := h
      refine ⟨_, aim_bound hr hj hi, ?_⟩
      intro n' r' j' i' hr' hj' hi' he'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := slots hr hr' hj hj' hi hi' (he.trans he'.symm)
      rfl
    · refine ⟨0, by norm_num, ?_⟩
      intro n r j i hr hj hi he
      exact False.elim (h ⟨n, r, j, i, hr, hj, hi, he⟩)
  choose t ht hp using exists_at
  exact ⟨t, ht, fun n r j i hr hj hi => hp _ n r j i hr hj hi rfl⟩

end Needle

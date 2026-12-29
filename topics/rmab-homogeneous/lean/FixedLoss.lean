import FixedCoins

/-!
When no A is drawn, only the b pulls and first-time entries from the
safe group can be live on the next step. The potential prices that
one-step delay and the finite supply of fresh entries.
-/
noncomputable section
namespace FixedArm
open State
set_option maxHeartbeats 1000000

lemma noA_binary (s : Config) : noA s = 0 ∨ noA s = 1 := by
  induction s with
  | nil => exact Or.inr rfl
  | cons x xs ih => cases x <;> simp [noA,a1,ih]

lemma nonnegative_counts (s : Config) : 0 ≤ safe s ∧ 0 ≤ atA s := by
  induction s with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨h,k⟩ := ih
    unfold safe at h
    unfold atA at k
    cases x <;> simp only [safe, atA, number,safe1,a1] <;> constructor <;> linarith

variable {s y : Config} {a : Action}

lemma budgets (len : s.length = a.length) :
    after safe1 s a ≤ safe s ∧
    after live1 s a + after safe1 s a ≤ live s + safe s ∧
    (noA s = 1 → after live1 s a + after safe1 s a ≤ pulls a + safe s) ∧
    payment s a ≤ pulls a + atA s + safe s ∧
    payment s a + after safe1 s a / 8 ≤ (s.length : ℝ) := by
  induction s generalizing a with
  | nil => cases a with
    | nil => norm_num [safe,live,atA,number,after,pulls,payment]
    | cons => simp at len
  | cons x xs ih =>
    cases a with
    | nil => simp at len
    | cons u us =>
      obtain ⟨hs,hl,hz,hr,hu⟩ := ih (Nat.succ.inj len)
      let v := next x u false
      let cost : ℝ := if u then 1 else 0
      have atom : safe1 v ≤ safe1 x ∧
          live1 v + safe1 v ≤ live1 x + safe1 x ∧
          (a1 x = 0 → live1 v + safe1 v ≤ cost + safe1 x) ∧
          reward x u ≤ cost + a1 x + safe1 x ∧ reward x u + safe1 v / 8 ≤ 1 := by
        cases x <;> cases u <;> norm_num [v, cost, next, live1, safe1, a1, reward]
      obtain ⟨h1,h2,h3,h4,h5⟩ := atom
      dsimp [cost,v] at *
      simp only [live, safe, atA, number, after, pulls, payment,
        Nat.cast_succ, noA] at *
      refine ⟨by linarith only [hs,h1], by linarith only [hl,h2], ?_,
        by linarith only [hr,h4], by linarith only [hu,h5]⟩
      intro he
      have split : a1 x = 0 ∧ noA xs = 1 := by
        cases x <;> simp [a1] at he ⊢ <;> assumption
      linarith only [h3 split.1, hz split.2]

def excess (b : ℕ) (v : ℝ) := max (v-b) 0
def carry (b : ℕ) (s : Config) := (1-noA s) * excess b (live s)
def V (b : ℕ) (p : ℝ) (s : Config) := (carry b s + safe s) / p + atA s
def U (b : ℕ) (p : ℝ) (s : Config) := (V b p s + safe s) / 9

lemma carry_nonneg (b : ℕ) (s : Config) : 0 ≤ carry b s := by
  rcases noA_binary s with h|h <;> simp [carry,h,excess]

lemma V_nonneg (b : ℕ) {p : ℝ} (hp : 0 < p) (s : Config) :
    0 ≤ V b p s :=
  add_nonneg (div_nonneg (add_nonneg (carry_nonneg b s) (nonnegative_counts s).1) hp.le)
    (nonnegative_counts s).2

lemma carry_bound {b : ℕ} (len : s.length = a.length) (pc : pulls a ≤ (b : ℝ)) :
    excess b (after live1 s a) + after safe1 s a ≤ carry b s + safe s := by
  obtain ⟨hs,hl,hz,_⟩ := budgets len
  rw [excess, ← le_sub_iff_add_le]
  refine max_le ?_ (by linarith [carry_nonneg b s])
  rcases noA_binary s with h|h
  · have lower : live s - (b:ℝ) ≤ carry b s := by
      simp [carry, h, excess]
    linarith
  · linarith [hz h, carry_nonneg b s]

lemma drift {b : ℕ} {p : ℝ} (hp : 0 < p) (prob : p = (1/2:ℝ)^s.length)
    (len : s.length = a.length) (pc : pulls a ≤ (b : ℝ)) :
    payment s a + joint s a (V b p) ≤ 3*(b:ℝ)/2 + safe s + V b p s := by
  let E := excess b (after live1 s a)
  have hE : 0 ≤ E := le_max_right _ _
  have major (t : Config) (ht : Outcome s a t) :
      V b p t ≤ (carry b s + safe s)/p + (-(E/p)) * noA t + atA t := by
    have h := carry_bound len pc
    have h' := div_le_div_of_nonneg_right h hp.le
    change (E + after safe1 s a) / p ≤ _ at h'
    rw [V, carry, ht.counts.1, ht.counts.2]
    change ((1-noA t)*E + after safe1 s a)/p + atA t ≤ _
    simp only [div_eq_mul_inv] at h' ⊢
    linarith only [h']
  have h := jmono major len
  rw [jadd, jadd, jconst len, jscale, meanA len] at h
  have hm := all_miss len
  rw [← prob] at hm
  have saved := mul_le_mul_of_nonneg_left hm (div_nonneg hE hp.le)
  rw [div_mul_cancel₀ _ hp.ne'] at saved
  have over : after live1 s a - (b:ℝ) ≤ E := le_max_left _ _
  have fee := (budgets len).2.2.2.1
  unfold V at *
  linarith only [h, saved, over, hE, fee, pc]

lemma global_drift {b : ℕ} {p : ℝ} (hp : 0 < p) (prob : p = (1/2:ℝ)^s.length)
    (len : s.length = a.length) (size : s.length = 2*b) (pc : pulls a ≤ (b : ℝ)) :
    payment s a + joint s a (U b p) ≤ 35/36 * (2*b:ℝ) + U b p s := by
  have h := drift hp prob len pc
  have major (t : Config) (ht : Outcome s a t) :
      U b p t ≤ (1/9) * V b p t + after safe1 s a / 9 := by
    rw [U, ht.counts.2]
    exact le_of_eq (by ring)
  have k := jmono major len
  rw [jadd, jscale, jconst len] at k
  have fee := (budgets len).2.2.2.2
  rw [size, Nat.cast_mul, Nat.cast_ofNat] at fee
  rw [U]
  linarith only [h, k, fee]

end FixedArm

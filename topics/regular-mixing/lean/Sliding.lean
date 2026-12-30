import Support

noncomputable section
namespace Mixing
open Finset

def acc (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, f i

lemma acc_succ (f : ℕ → ℝ) (n : ℕ) : acc f (n+1) = acc f n + f n :=
  sum_range_succ _ n

lemma acc_shift (f : ℕ → ℝ) (n : ℕ) :
    acc (fun i => f (i+1)) n = acc f n + f n - f 0 := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc_succ, acc_succ, ih]; ring

lemma acc_mono {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (n : ℕ) :
    acc f n ≤ acc g n :=
  sum_le_sum (fun i _ => h i)

lemma acc_bound {f : ℕ → ℝ} {M : ℝ} (h : ∀ i, |f i| ≤ M) (n : ℕ) :
    |acc f n| ≤ n*M := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    rw [acc_succ, Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (h n))

lemma acc_neg (f : ℕ → ℝ) (n : ℕ) : acc (fun i => -f i) n = -acc f n := by
  simp [acc]

lemma acc_linear (u v : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    acc (fun i => u*f i + v) n = u*acc f n + n*v := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc_succ, acc_succ, ih, Nat.cast_succ]; ring

def slide (k : ℕ) (w : Policy) (i : ℕ) : ℝ := count w i k

lemma slide_step (k : ℕ) (w : Policy) (n : ℕ) :
    acc (slide (k+1) w) n = acc (slide k w) n + X w n + slide k w n - slide k w 0 := by
  have h (i : ℕ) : slide (k+1) w i = slide k w (i+1) + bit w i := by
    simp [slide, cnt_left, bit]
  induction n with
  | zero => simp [acc, X, count]
  | succ n ih => rw [acc_succ, acc_succ, X_succ, h, ih]; ring

lemma slide_bound (k : ℕ) (w : Policy) (n : ℕ) :
    |acc (slide k w) n - k*X w n| ≤ (k : ℝ)^2 := by
  induction k with
  | zero => simp [slide, acc, count]
  | succ k ih =>
    rw [slide_step, Nat.cast_succ]
    have h (i : ℕ) : 0 ≤ slide k w i ∧ slide k w i ≤ k := by
      unfold slide
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast count_le w i k⟩
    obtain ⟨hi, hj⟩ := abs_le.mp ih
    rw [abs_le]
    constructor <;> linarith [h n, h 0]

variable {t : ℝ} {f h : Score}

lemma reduce_touch (hf : Touch t f 0) (hu : ∀ w n, h w n ≤ f w n)
    (hl : ∀ n, f (mech t) n = h (mech t) n) : Touch t h 0 := by
  obtain ⟨u, v, ⟨B, hh⟩, C, hc⟩ := hf
  exact ⟨u, v, ⟨B, fun w n => (hu w n).trans (hh w n)⟩,
    C, fun n => (hc n).trans_eq (hl n)⟩

lemma slide_touch (ht : 0 ≤ t) (ht' : t ≤ 1) (k : ℕ) (u v : ℝ) :
    Touch t (fun w n => acc (fun i => u*slide k w i + v) n) 0 := by
  apply (linear_touch ht ht' (u*k) v).of_close (B := |u| * (k : ℝ)^2)
  intro w n
  rw [acc_linear, abs_sub_comm, show u*acc (slide k w) n+n*v-(u*k*X w n+n*v) =
    u*(acc (slide k w) n-k*X w n) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (slide_bound k w n) (abs_nonneg _)

end Mixing
end

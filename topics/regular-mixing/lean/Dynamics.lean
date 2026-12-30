import Support

noncomputable section
namespace Mixing
open Finset

def step (a b : ℝ) (c : Bool) (x : ℝ) : ℝ := if c then a*x else 1-b+b*x
def fee (A B l : ℝ) (c : Bool) (x : ℝ) : ℝ := if c then A+l*x else B

def run (a b p : ℝ) (w : Policy) : ℕ → ℝ
  | 0 => p
  | n+1 => step a b (w n) (run a b p w n)

def money (a b A B l p : ℝ) (w : Policy) : ℕ → ℝ
  | 0 => 0
  | n+1 => money a b A B l p w n + fee A B l (w n) (run a b p w n)

variable {a b p q A B l : ℝ}

lemma transient {x y f g : ℕ → ℝ} {r L : ℝ} (hr : r < 1) (hL : 0 ≤ L)
    (h0 : f 0 = g 0)
    (hx : ∀ i, |x (i+1) - y (i+1)| ≤ r*|x i - y i|)
    (hf : ∀ i, |(f (i+1)-f i) - (g (i+1)-g i)| ≤ L*|x i - y i|)
    (n : ℕ) : |f n - g n| ≤ L/(1-r)*|x 0 - y 0| := by
  let C := L/(1-r)
  have hp : 0 < 1-r := by linarith
  have hc : 0 ≤ C := div_nonneg hL hp.le
  have eq : C*(1-r) = L := div_mul_cancel₀ L hp.ne'
  have h : |f n - g n| + C*|x n - y n| ≤ C*|x 0 - y 0| := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have e : f (n+1)-g (n+1) = f n - g n + ((f (n+1)-f n) - (g (n+1)-g n)) := by ring
      rw [e]
      refine (add_le_add_left (abs_add_le _ _) _).trans ?_
      linarith [hf n, mul_le_mul_of_nonneg_left (hx n) hc,
        congrArg (fun t => t*|x n-y n|) eq]
  exact (le_add_of_nonneg_right (mul_nonneg hc (abs_nonneg _))).trans h

lemma money_close (ha : |a| < 1) (hb : |b| < 1) (w : Policy) (n : ℕ) :
    |money a b A B l p w n - money a b A B l q w n| ≤
      |l|/(1-max |a| |b|)*|p-q| := by
  refine transient (x := run a b p w) (y := run a b q w)
    (f := money a b A B l p w) (g := money a b A B l q w)
    (max_lt ha hb) (abs_nonneg l) rfl ?_ ?_ n
  · intro i
    rw [run, run]
    generalize run a b p w i = s
    generalize run a b q w i = t
    cases w i
    · simp only [step, Bool.false_eq_true, ite_false]
      rw [show (1-b+b*s) - (1-b+b*t) = b*(s-t) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    · simp only [step, ite_true]
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · intro i
    rw [money, money, add_sub_cancel_left, add_sub_cancel_left]
    cases w i
    · simp [fee, mul_nonneg (abs_nonneg l) (abs_nonneg _)]
    · simp only [fee, ite_true, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, le_refl]

lemma run_bound (ha : |a| < 1) (hb : |b| < 1) (w : Policy) (n : ℕ) :
    |run a b 0 w n| ≤ |1-b|/(1-max |a| |b|) := by
  let C := |1-b|/(1-max |a| |b|)
  have hp : 0 < 1-max |a| |b| := sub_pos.mpr (max_lt ha hb)
  have hc : 0 ≤ C := div_nonneg (abs_nonneg _) hp.le
  have eq : C*(1-max |a| |b|) = |1-b| := div_mul_cancel₀ _ hp.ne'
  change _ ≤ C
  induction n with
  | zero => simpa [run] using hc
  | succ n ih =>
    rw [run]
    cases w n
    · simp only [step, Bool.false_eq_true, ite_false]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_left ih (abs_nonneg b),
        mul_le_mul_of_nonneg_right (le_max_right |a| |b|) hc]
    · simp only [step, ite_true, abs_mul]
      exact (mul_le_mul_of_nonneg_left ih (abs_nonneg a)).trans
        (mul_le_of_le_one_left hc ha.le)

lemma wins_point (ha : |a| < 1) (hb : |b| < 1) {w : Policy} (hw : SimpleWord w)
    {g E H : ℝ} (hl : ∀ n : ℕ, n*g-E ≤ money a b A B l p w n)
    (hu : ∀ v n, money a b A B l 0 v n ≤ n*g+H) : Wins (money a b A B l 0) SimpleWord := by
  refine wins_of_sandwich hw (B := E+|l|/(1-max |a| |b|)*|p-0|) ?_ hu
  intro n
  linarith [hl n, (abs_le.mp (money_close (A:=A) (B:=B) (l:=l) (p:=p) (q:=0)
    ha hb w n)).2]

end Mixing
end

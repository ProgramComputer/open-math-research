import Dynamics
import Coding

noncomputable section
namespace Mixing
open Finset

def slope (d : Rule) := d.first-d.second
def diffPay (d : Rule) := d.r₁-d.r₂
def fixed (d : Rule) := d.second/(1-slope d)
def scores (D : System) (p : ℝ) : Score := fun w n => total D w p n

lemma total_next (D : System) (w : Policy) (p : ℝ) (n : ℕ) :
    total D w p (n+1) = total D w p n + (D (w n)).pay (law D w p n) :=
  sum_range_succ _ n

lemma act_diff (d : Rule) (p q : ℝ) : d.act p - d.act q = slope d*(p-q) := by
  unfold Rule.act slope
  ring

lemma pay_diff (d : Rule) (p q : ℝ) : d.pay p - d.pay q = diffPay d*(p-q) := by
  unfold Rule.pay diffPay
  ring

lemma fixed_point (d : Rule) (h : d.good) : d.act (fixed d) = fixed d := by
  have ha : |slope d| < 1 := h.2.2.2.2
  have he : fixed d * (1-slope d) = d.second :=
    div_mul_cancel₀ _ (sub_pos.mpr (abs_lt.mp ha).2).ne'
  have h0 : d.act 0 = d.second := by simp [Rule.act]
  linarith [act_diff d (fixed d) 0]

def sensitivity (D : System) :=
  max |diffPay (D true)| |diffPay (D false)| /
    (1-max |slope (D true)| |slope (D false)|)

variable {D : System}

lemma cost_distance (hd : ∀ c, (D c).good) (w : Policy) (n : ℕ) (p q : ℝ) :
    |total D w p n - total D w q n| ≤ sensitivity D * |p-q| := by
  have h : max |slope (D true)| |slope (D false)| < 1 :=
    max_lt (hd true).2.2.2.2 (hd false).2.2.2.2
  refine transient (x := law D w p) (y := law D w q)
    (f := total D w p) (g := total D w q) h
    (le_max_of_le_left (abs_nonneg (diffPay (D true)))) ?_ ?_ ?_ n
  · simp [total]
  · intro i
    rw [law, law, act_diff, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    cases w i
    · exact le_max_right _ _
    · exact le_max_left _ _
  · intro i
    rw [total_next, total_next, add_sub_cancel_left, add_sub_cancel_left, pay_diff, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    cases w i
    · exact le_max_right _ _
    · exact le_max_left _ _

lemma interchange (D : System) (w : Policy) (p : ℝ) (n : ℕ) :
    total (fun c => D (!c)) w p n = total D (flip w) p n := by
  have e (i : ℕ) : law (fun c => D (!c)) w p i = law D (flip w) p i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [law, law, ih]; rfl
  unfold total
  apply sum_congr rfl
  intro i _
  rw [e]
  rfl

lemma prefix_total (D : System) (c : Bool) (w : Policy) (p : ℝ) (n : ℕ) :
    total D (prefixLetter c w) p (n+1) = (D c).pay p + total D w ((D c).act p) n := by
  have e (i : ℕ) : law D (prefixLetter c w) p (i+1) = law D w ((D c).act p) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [law, ih, law, prefixLetter]
  induction n with
  | zero => simp [total, prefixLetter, law]
  | succ n ih =>
    rw [total_next, total_next D w, ih, e, prefixLetter, add_assoc]

end Mixing
end

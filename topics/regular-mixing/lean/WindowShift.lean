import WindowChord
import Dynamics

noncomputable section
namespace Mixing
open Finset

def remW (a b : ℝ) (k : ℕ) (w : Policy) (i : ℕ) :=
  ((1-run a b 0 w i)*prodW a b k (count w i k) +
    b*(1-a)*difW a b k (count w i k)) * bit w (i+k)

def totalW (a b : ℝ) (k : ℕ) (w : Policy) (i : ℕ) :=
  remW a b k w i + (1-a)*(1-b)*Wcost a b (k+1) w i

lemma costW_append (a b : ℝ) (k : ℕ) (w : Policy) (i : ℕ) :
    Wcost a b (k+1) w i =
    b*Wcost a b k w i + difW a b k (count w i k) * bit w (i+k) := by
  unfold Wcost
  rw [count]
  cases hw : w (i+k) <;> simp [bit, hw]
  · exact (zeros a b (count_le w i k)).2.2
  · rw [costW]

lemma shift_left (a b : ℝ) (k : ℕ) (w : Policy) (i : ℕ) :
    remW a b k w (i+1) =
    ((1-run a b 0 w i)*prodW a b (k+1) (count w i (k+1)) +
      (1-a)*difW a b (k+1) (count w i (k+1))) * bit w (i+(k+1)) := by
  unfold remW
  rw [show i+1+k = i+(k+1) by omega, run, cnt_left]
  cases hw : w i
  · have h := zeros a b (count_le w (i+1) k)
    simp only [step, Bool.false_eq_true, ite_false, Nat.add_zero, h.1, h.2.1]
    ring
  · simp only [step, ite_true, prodW, difW]
    ring

lemma window_identity (a b : ℝ) (k : ℕ) (w : Policy) (i : ℕ) :
    totalW a b k w i = totalW a b (k+1) w i +
      (1-a)*(1-b)^2*Wcost a b (k+1) w i + remW a b k w i - remW a b k w (i+1) := by
  rw [shift_left, totalW, totalW, costW_append a b (k+1)]
  unfold remW
  ring

lemma window_telescopes (a b : ℝ) (k : ℕ) (w : Policy) (n : ℕ) :
    acc (totalW a b k w) n = acc (totalW a b (k+1) w) n +
      (1-a)*(1-b)^2*acc (Wcost a b (k+1) w) n + remW a b k w 0 - remW a b k w n := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    rw [acc_succ, acc_succ, acc_succ, ih, window_identity a b k w n]
    ring

lemma origin (a b : ℝ) (w : Policy) (i : ℕ) :
    totalW a b 0 w i = (1-run a b 0 w i)*bit w i := by
  rw [totalW, remW, costW_append]
  simp [Wcost, count, prodW, difW, costW]

lemma money_windows (a b A B l : ℝ) (w : Policy) (n : ℕ) :
    money a b A B l 0 w n = (A+l-B)*X w n + n*B + l*(-acc (totalW a b 0 w) n) := by
  induction n with
  | zero => simp [money, X, count, acc]
  | succ n ih =>
    rw [money, acc_succ, X_succ, Nat.cast_succ, origin, ih]
    cases hw : w n <;> simp [bit, hw, fee] <;> ring

end Mixing
end

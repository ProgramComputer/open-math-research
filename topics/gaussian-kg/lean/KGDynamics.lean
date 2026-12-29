import KGRegular
import Mathlib.Analysis.SpecificLimits.Basic

/-! A geometric annuity. Revealing the mean after the first pull gives an upper
bound. Committing to a fixed block before deciding gives a lower bound. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section
namespace Bonus

def A (g : ℝ) (t : ℕ) : ℝ := (1-g^t)/(1-g)

structure Discount (g : ℝ) : Prop where
  pos : 0 < g
  lt : g < 1

variable {g : ℝ} {n : ℕ}

lemma Discount.gap (h : Discount g) : 0 < 1-g := sub_pos.mpr h.lt

lemma a_pos (h : Discount g) (t : ℕ) : 0 ≤ A g t :=
  div_nonneg (sub_nonneg.mpr (pow_le_one₀ h.pos.le h.lt.le)) h.gap.le

lemma a_cap (h : Discount g) (t : ℕ) : A g t ≤ 1/(1-g) :=
  div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg h.pos.le _)) h.gap.le

lemma a_next (h : Discount g) (t : ℕ) : A g (t+1) = 1 + g*A g t := by
  unfold A
  rw [pow_succ]
  have := h.gap
  field_simp
  ring

lemma a_grow (h : Discount g) (t : ℕ) : A g t ≤ A g (t+1) := by
  apply div_le_div_of_nonneg_right _ h.gap.le
  rw [pow_succ]
  exact sub_le_sub_left (mul_le_of_le_one_right (pow_nonneg h.pos.le _) h.lt.le) _

lemma a_count (h : Discount g) (t : ℕ) : A g t ≤ t := by
  induction t with
  | zero => simp [A]
  | succ t ih =>
    rw [a_next h]
    push_cast
    linarith [mul_le_of_le_one_left (a_pos h t) h.lt.le]

lemma a_limit (h : Discount g) : Tendsto (A g) atTop (𝓝 (1/(1-g))) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h.pos.le h.lt).const_sub 1
  simp only [sub_zero] at ht
  exact ht.div_const (1-g)

lemma v_eq (g : ℝ) (t : ℕ) (hn : 0 < n) (x : ℝ) :
    V g (t+1) n x = max (x + g*P (step n) (V g t (n+1)) x) 0 := by
  rw [V, shock_eq hn]
  rfl

lemma w_eq (g : ℝ) (t : ℕ) (hn : 0 < n) (x : ℝ) :
    W g t n x = max (x + g*A g t*U (step n) x) 0 := by
  rw [W, shock_eq hn]
  rfl

lemma v_good (h : Discount g) (t : ℕ) (hn : 0 < n) : Good (V g t n) := by
  induction t generalizing n with
  | zero => exact good_zero
  | succ t ih =>
    rw [funext (v_eq g t hn)]
    exact ((ih (Nat.succ_pos n)).avg _).stop h.pos.le

lemma v_nn (g : ℝ) (t n : ℕ) (x : ℝ) : 0 ≤ V g t n x := by
  cases t with
  | zero => exact le_rfl
  | succ t => rw [V]; exact le_max_right _ _

lemma v_aff (h : Discount g) (t : ℕ) (hn : 0 < n) (x : ℝ) :
    x ≤ V g (t+1) n x := by
  rw [v_eq g t hn]
  exact (le_add_of_nonneg_right (mul_nonneg h.pos.le
    (integral_nonneg fun z => v_nn g t (n+1) (x+z)))).trans (le_max_left _ _)

lemma v_grow (h : Discount g) (t : ℕ) (hn : 0 < n) (x : ℝ) :
    V g t n x ≤ V g (t+1) n x := by
  induction t generalizing n x with
  | zero => exact v_nn g 1 n x
  | succ t ih =>
    rw [v_eq g (t+1) hn, v_eq g t hn]
    exact max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (integral_mono ((v_good h t (Nat.succ_pos n)).int _ x)
        ((v_good h (t+1) (Nat.succ_pos n)).int _ x) (fun _ => ih (Nat.succ_pos n) _))
      h.pos.le)) le_rfl

lemma reveal_step (h : Discount g) (t : ℕ) (hn : 0 < n) (x : ℝ)
    (hp : ∀ y, V g t (n+1) y ≤ A g t * U ((n+1 : ℕ) : ℝ≥0)⁻¹ y) :
    P (step n) (V g t (n+1)) x ≤ A g t * U (n : ℝ≥0)⁻¹ x := by
  have hi := integral_mono ((v_good h t (Nat.succ_pos n)).int (step n) x)
    (((good_U ((n+1 : ℕ) : ℝ≥0)⁻¹).int (step n) x).const_mul (A g t))
    (fun z => hp (x+z))
  rw [integral_const_mul] at hi
  rw [← variance_sum hn, ← combine]
  exact hi

lemma reveal (h : Discount g) (t : ℕ) (hn : 0 < n) (x : ℝ) :
    V g t n x ≤ A g t * U (n : ℝ≥0)⁻¹ x := by
  induction t generalizing n x with
  | zero => simp [V,A]
  | succ t ih =>
    rw [v_eq g t hn]
    refine max_le ?_ (mul_nonneg (a_pos h _) (u_nonneg _ _))
    rw [a_next h, add_mul, one_mul, mul_assoc]
    exact add_le_add (u_ge _ _) (mul_le_mul_of_nonneg_left
      (reveal_step h t hn x (ih (Nat.succ_pos n))) h.pos.le)

lemma upper_stop (h : Discount g) (hn : 0 < n) (l : ℝ)
    (hl : g*(1/(1-g))*U (n : ℝ≥0)⁻¹ (-l) ≤ l) (t : ℕ) :
    V g (t+1) n (-l) = 0 := by
  rw [v_eq g t hn, max_eq_right]
  have hp := reveal_step h t hn (-l) (reveal h t (Nat.succ_pos n))
  have hh := mul_le_mul_of_nonneg_left
    (hp.trans (mul_le_mul_of_nonneg_right (a_cap h t) (u_nonneg _ _))) h.pos.le
  rw [mul_assoc] at hl
  linarith

theorem gi_exists (h : Discount g) (hn : 0 < n) :
    ∃ b, IsBonus (fun t => V g (t+1) n) b ∧
      ∀ l, b ≤ l ↔ ∀ t, V g (t+1) n (-l) = 0 := by
  apply limiting_charge _ (fun t => v_good h _ hn) (fun t => v_nn g _ n)
    (fun t => v_aff h t hn) (fun t => v_grow h (t+1) hn)
  have hp := h.gap
  have hg := h.pos
  have hc : 0 ≤ g*(1/(1-g)) := by positivity
  refine ⟨_,upper_stop h hn (g*(1/(1-g))*U (n : ℝ≥0)⁻¹ 0) ?_⟩
  exact mul_le_mul_of_nonneg_left
    (u_mono _ (neg_nonpos.mpr (mul_nonneg hc (u_nonneg _ _)))) hc

end Bonus

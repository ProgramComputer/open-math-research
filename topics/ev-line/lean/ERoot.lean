import EQuestion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An elementary construction to keep the checked dependencies small. -/
noncomputable section
namespace EV

def root (x : ℝ) : ℝ := sSup {t : ℝ | 0 ≤ t ∧ t^2 ≤ x}

theorem root_spec {x : ℝ} (hx : 0 ≤ x) : 0 ≤ root x ∧ root x ^ 2 = x := by
  let S := {t : ℝ | 0 ≤ t ∧ t^2 ≤ x}
  have hz : 0 ∈ S := ⟨le_rfl, by simpa using hx⟩
  have hn : S.Nonempty := ⟨0,hz⟩
  have hb : BddAbove S := by
    refine ⟨x+1, ?_⟩
    intro t ht
    exact le_of_sq_le_sq (ht.2.trans (by nlinarith [sq_nonneg x])) (by linarith)
  let a := sSup S
  have ha : 0 ≤ a := le_csSup hb hz
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · change a^2 ≤ x
    by_contra! h
    have hp : 0 < a := lt_of_le_of_ne ha (by rintro he; rw [← he] at h; linarith)
    let d := (a^2-x)/(2*a)
    have hd : 0 < d := div_pos (by linarith) (by linarith)
    have de : d*(2*a)=a^2-x := div_mul_cancel₀ _ (by linarith)
    have bd : a ≤ a-d := by
      apply csSup_le hn
      intro b hb'
      exact le_of_sq_le_sq (hb'.2.trans (by nlinarith [sq_nonneg d]))
        (by apply le_of_mul_le_mul_right _ hp; nlinarith)
    linarith
  · change x ≤ a^2
    by_contra! h
    let d := min 1 ((x-a^2)/(2*a+1))
    have hd : 0 < d := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have he : d*(2*a+1) ≤ x-a^2 := (le_div_iff₀ (by linarith : 0 < 2*a+1)).mp
      (min_le_right _ _)
    have h1 : d ≤ 1 := min_le_left _ _
    have hm : a+d ∈ S := ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]⟩
    have : a+d ≤ a := le_csSup hb hm
    linarith

theorem root_pos {x : ℝ} (hx : 0 < x) : 0 < root x := by
  obtain ⟨h,e⟩ := root_spec hx.le
  exact lt_of_le_of_ne h (by rintro he; rw [← he] at e; linarith)

def utility (x : ℝ) := 2 * root x
def slope (x : ℝ) := 1 / root x

theorem root_sq {a : ℝ} (ha : 0 ≤ a) : root (a^2) = a := by
  obtain ⟨h,e⟩ := root_spec (sq_nonneg a)
  exact le_antisymm (le_of_sq_le_sq e.le ha) (le_of_sq_le_sq e.ge h)

theorem increase (x y : ℝ) (hx : 0 ≤ x) (hy : x < y) : utility x < utility y := by
  have hw := (root_spec hx).2
  obtain ⟨h,e⟩ := root_spec (hx.trans hy.le)
  exact mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left₀ 2 h (by linarith)) (by norm_num)

theorem concavity (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y)
    (ht : 0 < t) (ht' : t < 1) :
    t*utility x+(1-t)*utility y < utility (t*x+(1-t)*y) := by
  have h := (root_spec hx).2
  have e := (root_spec hy).2
  have hn : root x - root y ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at h
    exact hne (h.symm.trans e)
  obtain ⟨hz,w⟩ := root_spec (add_nonneg (mul_nonneg ht.le hx)
    (mul_nonneg (sub_nonneg.mpr ht'.le) hy))
  have hp := mul_pos (mul_pos ht (sub_pos.mpr ht')) (sq_pos_of_ne_zero hn)
  have he : t*root x + (1-t)*root y < root (t*x+(1-t)*y) :=
    lt_of_pow_lt_pow_left₀ 2 hz (by rw [w]; linarith only [hp, congrArg (fun v => t*v) h, congrArg (fun v => (1-t)*v) e])
  unfold utility
  linarith only [he]

end EV

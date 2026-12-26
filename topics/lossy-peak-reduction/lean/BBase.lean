import BQuestion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

/-! Generalized averages and their offline comparison. -/

noncomputable section
namespace Shaving
open Finset

variable {p : Data} {s t i : ℕ}

lemma inc_top (f : ℕ → ℝ) (h : s ≤ t) :
    ∑ j ∈ Ico s (t+1), f j = ∑ j ∈ Ico s t, f j + f t := by
  have e : Ico s (t+1) = insert t (Ico s t) := by
    ext j
    simp only [mem_Ico, mem_insert]
    omega
  rw [e, sum_insert (by simp), add_comm]

lemma inc_bot (f : ℕ → ℝ) (h : s < t) :
    ∑ j ∈ Ico s t, f j = f s + ∑ j ∈ Ico (s+1) t, f j := by
  have e : Ico s t = insert s (Ico (s+1) t) := by
    ext j
    simp only [mem_Ico, mem_insert]
    omega
  rw [e, sum_insert (by simp)]

lemma debit_strict {r : ℝ} (hr : 0 < r) : StrictMono (debit r) := by
  intro x y h
  apply max_lt
  · exact lt_of_lt_of_le h (le_max_left _ _)
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h hr) (le_max_right _ _)

lemma debit_lip {u v r : ℝ} (hr : r ≤ 1) (hu : u ≤ v) :
    debit r v ≤ debit r u + (v - u) := by
  unfold debit
  apply max_le
  · linarith [le_max_left u (r*u)]
  · linarith [le_max_right u (r*u), mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu)]

lemma total_anti (p : Data) (h : s < t) (ht : t ≤ p.n) :
    StrictAnti (total p s t) := by
  intro x y xy
  have lt : ∀ j ∈ Ico s t, debit (p.r j) (p.d j-y) < debit (p.r j) (p.d j-x) := by
    intro j hj
    exact debit_strict (p.eff j ((mem_Ico.mp hj).2.trans_le ht)).1 (sub_lt_sub_left xy _)
  have hs : s ∈ Ico s t := mem_Ico.mpr ⟨le_rfl, h⟩
  exact sum_lt_sum (fun j hj => (lt j hj).le) ⟨s, hs, lt s hs⟩

lemma total_lip (p : Data) (ht : t ≤ p.n) {u v : ℝ} (hu : u ≤ v) :
    total p s t u ≤ total p s t v + ((Ico s t).card : ℝ) * (v-u) := by
  unfold total
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hr := (p.eff j ((mem_Ico.mp hj).2.trans_le ht)).2
  have h := debit_lip hr (sub_le_sub_left hu (p.d j))
  linarith

/-- A strictly decreasing function of bounded slope attains every level
between a lower and an upper test value. -/
private lemma crossing (f : ℝ → ℝ) (a M : ℝ) (hM : 0 < M)
    (anti : StrictAnti f) (lip : ∀ {u v}, u ≤ v → f u ≤ f v + M * (v-u))
    (l r : ℝ) (hl : a ≤ f l) (hr : f r ≤ a) : ∃ u, f u = a := by
  let S := {v | a ≤ f v}
  have ne : S.Nonempty := ⟨l,hl⟩
  have bd : BddAbove S := ⟨r,fun v (h : a ≤ f v) => le_of_not_gt fun hh => not_lt_of_ge (hr.trans h) (anti hh)⟩
  let u := sSup S
  refine ⟨u, le_antisymm ?_ ?_⟩
  · by_contra! h
    let e := (f u - a) / (2 * M)
    have he : 0 < e := div_pos (sub_pos.mpr h) (by linarith)
    have eq : e*(2*M) = f u-a := div_mul_cancel₀ _ (by linarith)
    have hu : u+e ∈ S := by
      change a ≤ f (u+e)
      linarith [lip (show u ≤ u+e by linarith)]
    exact (not_lt_of_ge (show u+e ≤ u from le_csSup bd hu)) (by linarith)
  · by_contra! h
    let e := (a - f u) / (2 * M)
    have he : 0 < e := div_pos (sub_pos.mpr h) (by linarith)
    have eq : e*(2*M) = a - f u := div_mul_cancel₀ _ (by linarith)
    obtain ⟨v, hv, hvu⟩ := exists_lt_of_lt_csSup ne (show u-e < u by linarith)
    have haz : a ≤ f (u-e) := le_trans (show a ≤ f v from hv) (anti hvu).le
    linarith [lip (show u-e ≤ u by linarith)]

lemma total_D (p : Data) {s t : ℕ} (ht : t ≤ p.n) : total p s t p.D ≤ p.B := by
  refine le_trans (sum_nonpos fun j hj => ?_) p.capacity
  have hj' := (mem_Ico.mp hj).2.trans_le ht
  have h := sub_nonpos.mpr (p.upper j hj')
  exact max_le h (mul_nonpos_of_nonneg_of_nonpos (p.eff j hj').1.le h)

lemma ga_eq (p : Data) (h : s < t) (ht : t ≤ p.n) : total p s t (ga p s t) = p.B := by
  have pos : 0 < ((Ico s t).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨s,mem_Ico.mpr ⟨le_rfl,h⟩⟩)
  let L := ((∑ j ∈ Ico s t, p.d j) - p.B) / ((Ico s t).card : ℝ)
  apply Classical.epsilon_spec (p := fun u => total p s t u = p.B)
  refine crossing _ _ _ pos (total_anti p h ht) (fun {_ _} huv => total_lip p ht huv)
    L p.D ?_ (total_D p ht)
  calc
    p.B = ∑ j ∈ Ico s t, (p.d j - L) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm _ L]
      unfold L
      rw [div_mul_cancel₀ _ pos.ne']
      ring
    _ ≤ _ := sum_le_sum fun _ _ => le_max_left _ _

lemma ga_le (p : Data) (h : s < t) (ht : t ≤ p.n) {R : ℝ}
    (hR : total p s t R ≤ p.B) : ga p s t ≤ R :=
  le_of_not_gt fun hh => not_lt_of_ge (hR.trans_eq (ga_eq p h ht).symm) (total_anti p h ht hh)

end Shaving

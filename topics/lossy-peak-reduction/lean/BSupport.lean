import BPower
import BBlock

/-! Supporting lines bound every interval. Their intercepts can be
added to a common budget before applying the harmonic inequality. -/

noncomputable section
namespace Shaving.Power
open Finset

variable {p : Device} {s t i : ℕ} {a : Rule} {f : ℝ → ℝ}

lemma cap_supported (r u : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (hu : 0 ≤ u) :
    Supported (capped r u) := by
  refine ⟨fun x => (le_max_left _ (r*x)).trans (le_max_left _ (-u)),?_,?_⟩
  · intro x h
    unfold capped debit
    rw [max_eq_left (show r*x ≤ x by linarith [mul_nonneg (sub_nonneg.mpr hr') h]),
      max_eq_left (show -u ≤ x by linarith)]
  · intro x hx
    rcases le_total (debit r x) (-u) with h | h
    · refine ⟨0,u,⟨le_rfl,zero_le_one⟩,hu,?_,fun y => ?_⟩
      · simp [capped,max_eq_right h]
      · rw [zero_mul,zero_sub]
        exact le_max_right _ _
    · refine ⟨r,0,⟨hr.le,hr'⟩,le_rfl,?_,fun y => ?_⟩
      · unfold capped
        rw [max_eq_left h, slope_eq hr' x, sub_zero]
        simp [slope,not_le.mpr hx]
      · rw [sub_zero]
        exact (le_max_right _ _).trans (le_max_left _ _)

def marginal (f : ℝ → ℝ) (v : ℝ) :=
  if v < 0 then Classical.epsilon (fun w : ℝ =>
    (0 ≤ w ∧ w ≤ 1) ∧ ∀ u, f v + w*(u-v) ≤ f u) else 1

lemma supporting (h : Supported f) (v : ℝ) :
    (0 ≤ marginal f v ∧ marginal f v ≤ 1) ∧
    ∀ u, f v + marginal f v*(u-v) ≤ f u := by
  unfold marginal
  split
  next hv =>
    obtain ⟨w,c,hw,_,he,lb⟩ := h.2.2 v hv
    apply Classical.epsilon_spec (p := fun w : ℝ =>
      (0 ≤ w ∧ w ≤ 1) ∧ ∀ u, f v + w*(u-v) ≤ f u)
    exact ⟨w,hw,fun u => by linarith [lb u]⟩
  next hv =>
    refine ⟨⟨zero_le_one,le_rfl⟩,fun u => ?_⟩
    rw [h.2.1 _ (le_of_not_gt hv)]
    linarith [h.1 u]

lemma increasing (h : Supported f) : Monotone f := by
  intro x y xy
  have hh := supporting h x
  exact (le_add_of_nonneg_right (mul_nonneg hh.1.1 (sub_nonneg.mpr xy))).trans (hh.2 y)

lemma slope_limit (h : Supported f) {x y : ℝ} (xy : x ≤ y) : f y ≤ f x + (y-x) := by
  have hh := supporting h y
  linarith [hh.2 x,mul_nonneg (sub_nonneg.mpr hh.1.2) (sub_nonneg.mpr xy)]

lemma load_D (p : Device) (s : ℕ) (ht : t ≤ p.n) : load p s t p.D ≤ p.B := by
  refine le_trans (sum_nonpos fun j hj => ?_) p.capacity
  have hi := (mem_Ico.mp hj).2.trans_le ht
  have h := p.law j hi
  exact (increasing h (sub_nonpos.mpr (p.upper j hi))).trans_eq (h.2.1 0 le_rfl)

lemma bounded (p : Device) (h : s < t) (ht : t ≤ p.n) :
    BddBelow {v | load p s t v ≤ p.B} := by
  have pos : 0 < ((Ico s t).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨s,mem_Ico.mpr ⟨le_rfl,h⟩⟩)
  refine ⟨((∑ i ∈ Ico s t, p.d i) - p.B) / ((Ico s t).card : ℝ), ?_⟩
  intro v hv
  have hl : ∑ i ∈ Ico s t, (p.d i-v) ≤ p.B :=
    le_trans (sum_le_sum fun i hi => (p.law i ((mem_Ico.mp hi).2.trans_le ht)).1 _) hv
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hl
  rw [div_le_iff₀ pos]
  linarith

lemma threshold_le (p : Device) (h : s < t) (ht : t ≤ p.n) {R : ℝ}
    (hR : load p s t R ≤ p.B) : threshold p s t ≤ R :=
  csInf_le (bounded p h ht) hR

lemma threshold_ok (p : Device) (h : s < t) (ht : t ≤ p.n) :
    load p s t (threshold p s t) ≤ p.B := by
  let M := ((Ico s t).card : ℝ)
  let v := threshold p s t
  have pos : 0 < M := Nat.cast_pos.mpr (card_pos.mpr ⟨s,mem_Ico.mpr ⟨le_rfl,h⟩⟩)
  by_contra! fail
  let e := (load p s t v - p.B) / M
  have he : 0 < e := div_pos (sub_pos.mpr fail) pos
  have ne : {u | load p s t u ≤ p.B}.Nonempty := ⟨p.D,load_D p _ ht⟩
  obtain ⟨u,hu,hvu⟩ := exists_lt_of_csInf_lt ne (show v < v + e by linarith)
  have uv : v ≤ u := threshold_le p h ht hu
  have hm : M * (u-v) < load p s t v - p.B := by
    have e' : u-v < e := by linarith
    rw [mul_comm]
    exact (lt_div_iff₀ pos).mp e'
  have hl : load p s t v ≤ load p s t u + M * (u-v) := by
    unfold load M
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h' := slope_limit (p.law i ((mem_Ico.mp hi).2.trans_le ht)) (sub_le_sub_left uv (p.d i))
    linarith
  exact (not_lt_of_ge (show load p s t v - p.B ≤ M * (u-v)
    by linarith [show load p s t u ≤ p.B from hu])) hm

end Shaving.Power

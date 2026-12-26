import BSupport

/-! The marginal conversion law can change from one slot to another.
The intercepts of the supporting lines increase the comparison budget
by exactly the amount recovered in the final sum. -/

noncomputable section
namespace Shaving.Power
open Finset

variable {p : Device} {s t i : ℕ} {a : Rule}

def cost (p : Device) (a : Rule) (s i : ℕ) :=
  p.f i (p.d i-draw p a s i)
def price (p : Device) (a : Rule) (s i : ℕ) :=
  marginal (p.f i) (p.d i-draw p a s i)
def credit (p : Device) (a : Rule) (s i : ℕ) :=
  price p a s i * (p.d i - draw p a s i) - cost p a s i

lemma affine (p : Device) (a : Rule) (s : ℕ) (hi : i < p.n) (u : ℝ) :
    price p a s i * (p.d i-u) - credit p a s i ≤ p.f i (p.d i-u) := by
  have h := (supporting (p.law i hi) (p.d i-draw p a s i)).2 (p.d i-u)
  unfold credit price cost
  linarith

lemma credit_nonneg (p : Device) (a : Rule) (s : ℕ) (hi : i < p.n) :
    0 ≤ credit p a s i := by
  have h := affine p a s hi (p.d i)
  rw [sub_self, mul_zero, (p.law i hi).2.1 _ le_rfl] at h
  linarith

lemma prefix_bound (p : Device) (a : Rule) (hi : s ≤ i) (hit : i < t) (ht : t ≤ p.n) :
    (1 + ∑ j ∈ Ico s i, price p a s j) * (p.D - threshold p s (i+1)) ≤
    (p.B + ∑ j ∈ Ico s t, credit p a s j) +
      (∑ j ∈ Ico s i, price p a s j * (p.D - p.d j)) + (p.D - p.d i) := by
  let u := threshold p s (i+1)
  let w := price p a s
  have h : ∑ j ∈ Ico s i, (w j * (p.d j-u)-credit p a s j) ≤ load p s i u :=
    sum_le_sum fun j hj =>
      affine p a s ((mem_Ico.mp hj).2.trans (hit.trans_le ht)) u
  have e : load p s i u + p.f i (p.d i-u) ≤ p.B := by
    unfold load
    rw [← inc_top _ hi]
    exact threshold_ok p (Nat.lt_succ_of_le hi) (hit.trans_le ht)
  have l := (p.law i (hit.trans_le ht)).1 (p.d i-u)
  have g : ∑ j ∈ Ico s i, w j * (p.d j-u) =
      (∑ j ∈ Ico s i, w j) * (p.D-u) - ∑ j ∈ Ico s i, w j * (p.D - p.d j) := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have cs : (∑ j ∈ Ico s i, credit p a s j) ≤ ∑ j ∈ Ico s t, credit p a s j := by
    refine sum_le_sum_of_subset_of_nonneg ?_
      (fun j hj _ => credit_nonneg p a s ((mem_Ico.mp hj).2.trans_le ht))
    exact fun j hj => mem_Ico.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.trans hit⟩
  rw [sum_sub_distrib] at h
  change (1 + ∑ j ∈ Ico s i, w j) * (p.D-u) ≤
    (p.B + ∑ j ∈ Ico s t, credit p a s j) +
      (∑ j ∈ Ico s i, w j * (p.D-p.d j)) + (p.D-p.d i)
  linarith only [h,e,g,l,cs]

lemma envelope_ge (p : Device) (h : s ≤ i) (hi : i < p.n) :
    threshold p s (i+1) ≤ envelope p i := by
  refine le_csSup ⟨p.D,?_⟩ ⟨s,i+1,Nat.lt_succ_of_le h, le_rfl,rfl⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact threshold_le p hu (hv.trans hi) (load_D p _ (hv.trans hi))

lemma draw_ge (p : Device) (a : Rule) (hi : s ≤ i) (hn : i < p.n) :
    denom p.toData a s * (p.D - draw p a s i) ≤ p.D - threshold p s (i+1) := by
  have h := denom_bounds p.toData a (Nat.lt_succ_of_le hi) hn
  have hd : 0 < denom p.toData a s := lt_of_lt_of_le zero_lt_one (h.1.trans h.2.1)
  have g : suggested p a s i ≤ draw p a s i :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left g p.D) hd.le) ?_
  cases a
  · change 0 < harmonic p.n at hd
    simp only [denom, suggested, sub_sub_cancel, mul_div_cancel₀ _ hd.ne']
    exact sub_le_sub_left (envelope_ge p hi hn) p.D
  · change 0 < harmonic (p.n-s) at hd
    simp only [denom, suggested, sub_sub_cancel, mul_div_cancel₀ _ hd.ne']
    exact le_rfl

lemma paid (p : Device) (a : Rule) (st : s < t) (hn : t ≤ p.n)
    (h1 : 0 ≤ p.d s - draw p a s s) :
    ∑ i ∈ Ico s t, cost p a s i ≤ p.B := by
  let w := price p a s
  let x := fun i => p.D - p.d i
  let y := fun i => p.D - threshold p s (i+1)
  let H := denom p.toData a s
  let c := credit p a s
  have hh := denom_bounds p.toData a st hn
  have pos : 0 < H := lt_of_lt_of_le zero_lt_one (hh.1.trans hh.2.1)
  have lt : ∀ i ∈ Ico s t, i < p.n := fun _ hi => (mem_Ico.mp hi).2.trans_le hn
  have hw : ∀ i ∈ Ico s t, 0 ≤ w i ∧ w i ≤ 1 :=
    fun i hi => (supporting (p.law i (lt i hi)) _).1
  have hx : ∀ i ∈ Ico s t, 0 ≤ x i :=
    fun i hi => sub_nonneg.mpr (p.upper i (lt i hi))
  have hfirst : w s = 1 := ite_eq_right (not_lt.mpr h1)
  have hc : 0 ≤ p.B + ∑ i ∈ Ico s t, c i :=
    add_nonneg p.capacity (sum_nonneg fun i hi => credit_nonneg p a s (lt i hi))
  have h := weighted (y := y) st hc hfirst hw hx
    (fun i hi => prefix_bound p a (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 hn)
  have ha := add_nonneg hc
    (sum_nonneg (s := Ico s t) (f := fun i => w i * x i)
      fun i hi => mul_nonneg (hw i hi).1 (hx i hi))
  have h' := h.trans (mul_le_mul_of_nonneg_right hh.2.1 ha)
  have bound : H * (((∑ i ∈ Ico s t, cost p a s i) + ∑ i ∈ Ico s t, c i) +
      ∑ i ∈ Ico s t, w i * x i) ≤
      H * ((p.B + ∑ i ∈ Ico s t, c i) + ∑ i ∈ Ico s t, w i * x i) := by
    refine le_trans ?_ h'
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have nv : cost p a s i + c i = w i * (p.d i - draw p a s i) := by
      unfold c credit w
      ring
    rw [nv]
    have step : H * (p.D - draw p a s i) ≤ y i :=
      draw_ge p a (mem_Ico.mp hi).1 (lt i hi)
    unfold x
    linarith only [mul_le_mul_of_nonneg_left step (hw i hi).1]
  exact le_of_add_le_add_right (le_of_add_le_add_right (le_of_mul_le_mul_left bound pos))

end Shaving.Power

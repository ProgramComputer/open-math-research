import BWeights

/-! The two supporting lines of the conversion function can be used
independently on each slot of an offline interval. -/

noncomputable section
namespace Shaving
open Finset

variable {p : Data} {s t i : ℕ} {a : Rule} {z : Bool}

def slope (r v : ℝ) := if 0 ≤ v then (1 : ℝ) else r

lemma slope_bounds (v : ℝ) {r : ℝ} (hr : 0 < r ∧ r ≤ 1) :
    0 ≤ slope r v ∧ slope r v ≤ 1 := by
  unfold slope
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨hr.1.le, hr.2⟩

lemma slope_lb (r v w : ℝ) : slope r v * w ≤ debit r w := by
  unfold slope debit
  split
  · rw [one_mul]
    exact le_max_left _ _
  · exact le_max_right _ _

lemma slope_eq {r : ℝ} (hr : r ≤ 1) (v : ℝ) : debit r v = slope r v * v := by
  unfold slope debit
  split
  next h =>
    rw [one_mul, max_eq_left (by linarith [mul_nonneg (sub_nonneg.mpr hr) h])]
  next h =>
    have e := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) (le_of_not_ge h)
    exact max_eq_right (by linarith)

def plan (p : Data) (a : Rule) (z : Bool) (s i : ℕ) :=
  floorAt z (target p a s i)

def weight (p : Data) (a : Rule) (z : Bool) (s i : ℕ) :=
  slope (p.r i) (p.d i - plan p a z s i)

def net (p : Data) (a : Rule) (z : Bool) (s i : ℕ) :=
  debit (p.r i) (p.d i - plan p a z s i)

def denom (p : Data) (a : Rule) (s : ℕ) :=
  match a with
  | .allIntervals => harmonic p.n
  | .sinceFull => harmonic (p.n - s)

lemma interval_bound (p : Data) (a : Rule) (z : Bool)
    (hi : s ≤ i) (hn : i < p.n) :
    (1 + ∑ j ∈ Ico s i, weight p a z s j) * (p.D - ga p s (i+1)) ≤
    p.B + (∑ j ∈ Ico s i, weight p a z s j * (p.D - p.d j)) + (p.D - p.d i) := by
  let u := ga p s (i+1)
  let w := weight p a z s
  have h : ∑ j ∈ Ico s i, w j * (p.d j-u) ≤ total p s i u :=
    sum_le_sum fun _ _ => slope_lb _ _ _
  have e : total p s i u + debit (p.r i) (p.d i-u) = p.B := by
    unfold total
    rw [← inc_top _ hi]
    exact ga_eq p (Nat.lt_succ_of_le hi) hn
  have l : p.d i-u ≤ debit (p.r i) (p.d i-u) := le_max_left _ _
  have g : ∑ j ∈ Ico s i, w j * (p.d j-u) =
      (∑ j ∈ Ico s i, w j) * (p.D-u) - ∑ j ∈ Ico s i, w j * (p.D - p.d j) := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change (1 + ∑ j ∈ Ico s i, w j) * (p.D-u) ≤
    p.B + (∑ j ∈ Ico s i, w j * (p.D-p.d j)) + (p.D-p.d i)
  linarith only [h,e,g,l]

lemma floor_ge (z : Bool) (u : ℝ) : u ≤ floorAt z u := by
  cases z
  · exact le_rfl
  · exact le_max_right _ _

lemma denom_bounds (p : Data) (a : Rule) (hs : s < t) (ht : t ≤ p.n) :
    1 ≤ harmonic (t-s) ∧ harmonic (t-s) ≤ denom p a s ∧ denom p a s ≤ harmonic p.n := by
  refine ⟨harm_pos (by omega), ?_⟩
  cases a <;> exact ⟨harm_mono (by omega),harm_mono (by omega)⟩

lemma worst_ge (p : Data) (h : s ≤ i) (hi : i < p.n) :
    ga p s (i+1) ≤ worst p i := by
  unfold worst
  refine le_csSup ⟨p.D,?_⟩ ⟨s,i+1,Nat.lt_succ_of_le h, le_rfl,rfl⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact ga_le p hu (hv.trans hi) (total_D p (hv.trans hi))

lemma plan_ge (p : Data) (a : Rule) (z : Bool) (hi : s ≤ i) (hn : i < p.n) :
    denom p a s * (p.D - plan p a z s i) ≤ p.D - ga p s (i+1) := by
  have h := denom_bounds p a (Nat.lt_succ_of_le hi) hn
  have hd : 0 < denom p a s := lt_of_lt_of_le zero_lt_one (h.1.trans h.2.1)
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (floor_ge z (target p a s i)) p.D) hd.le) ?_
  cases a
  · change 0 < harmonic p.n at hd
    simp only [denom, target, sub_sub_cancel, mul_div_cancel₀ _ hd.ne']
    exact sub_le_sub_left (worst_ge p hi hn) p.D
  · change 0 < harmonic (p.n-s) at hd
    simp only [denom, target, sub_sub_cancel, mul_div_cancel₀ _ hd.ne']
    exact le_rfl

/-- A block can start with a discharge or a tie. A charging first
slot from full resets the next block immediately and needs no lemma. -/
lemma block (p : Data) (a : Rule) (z : Bool) (st : s < t) (hn : t ≤ p.n)
    (h1 : 0 ≤ p.d s - plan p a z s s) :
    ∑ i ∈ Ico s t, net p a z s i ≤ p.B := by
  let w := weight p a z s
  let x := fun i => p.D - p.d i
  let y := fun i => p.D - ga p s (i+1)
  let H := denom p a s
  have hh := denom_bounds p a st hn
  have pos : 0 < H := lt_of_lt_of_le zero_lt_one (hh.1.trans hh.2.1)
  have lt : ∀ i ∈ Ico s t, i < p.n := fun _ hi => (mem_Ico.mp hi).2.trans_le hn
  have hw : ∀ i ∈ Ico s t, 0 ≤ w i ∧ w i ≤ 1 :=
    fun i hi => slope_bounds _ (p.eff i (lt i hi))
  have hx : ∀ i ∈ Ico s t, 0 ≤ x i :=
    fun i hi => sub_nonneg.mpr (p.upper i (lt i hi))
  have hfirst : w s = 1 := ite_eq_left h1
  have h := weighted (y := y) st p.capacity hfirst hw hx
    (fun i hi => interval_bound p a z (mem_Ico.mp hi).1 (lt i hi))
  have ha := add_nonneg p.capacity
    (sum_nonneg (s := Ico s t) (f := fun i => w i * x i)
      fun i hi => mul_nonneg (hw i hi).1 (hx i hi))
  have h' := h.trans (mul_le_mul_of_nonneg_right hh.2.1 ha)
  have bound : H * ((∑ i ∈ Ico s t, net p a z s i) + ∑ i ∈ Ico s t, w i * x i) ≤
      H * (p.B + ∑ i ∈ Ico s t, w i * x i) := by
    refine le_trans ?_ h'
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have nv : net p a z s i = w i * (p.d i - plan p a z s i) :=
      slope_eq (p.eff i (lt i hi)).2 _
    rw [nv]
    have step : H * (p.D - plan p a z s i) ≤ y i :=
      plan_ge p a z (mem_Ico.mp hi).1 (lt i hi)
    unfold x
    linarith only [mul_le_mul_of_nonneg_left step (hw i hi).1]
  exact le_of_add_le_add_right (le_of_mul_le_mul_left bound pos)

end Shaving

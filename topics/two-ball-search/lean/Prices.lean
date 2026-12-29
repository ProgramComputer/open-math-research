import Filling

noncomputable section
open Finset
open scoped Classical
namespace PairSearch

variable {s u : Finset ℕ} {c l : ℕ → ℝ} {x i j : ℕ} {p : Play}


def price (x : ℕ) (a v : ℝ) (l : ℕ → ℝ) (i : ℕ) :=
  if i = x then v else min v (a + l i)

def lag (x : ℕ) (a v : ℝ) (l : ℕ → ℝ) (i : ℕ) :=
  if i = x then 0 else max 0 ((a + l i - v) / a)

variable {a v : ℝ}

theorem price_top (x : ℕ) (a v : ℝ) (l : ℕ → ℝ) : price x a v l x = v := by simp [price]

theorem price_le (x : ℕ) (a v : ℝ) (l : ℕ → ℝ) (i : ℕ) : price x a v l i ≤ v := by
  unfold price
  split
  · exact le_rfl
  exact min_le_left ..

theorem price_mono (hi : i ≠ x) (hj : j ≠ x) (h : l j ≤ l i) :
    price x a v l j ≤ price x a v l i := by
  simp only [price,hi,hj,↓reduceIte]
  exact min_le_min_left _ (add_le_add_right h _)

theorem price_desc (h : Desc s l) (he : ∀ i ∈ s, x < i) :
    Desc (insert x s) (price x a v l) := by
  intro i hi j hj hij
  rcases mem_insert.mp hi with rfl|hi'
  · rw [price_top]
    exact price_le ..
  rcases mem_insert.mp hj with rfl|hj'
  · exact ((he i hi').not_ge hij).elim
  exact price_mono (he _ hi').ne' (he _ hj').ne' (h i hi' j hj' hij)

theorem lag_mono (hi : i ≠ x) (hj : j ≠ x) (ha : 0 < a) (h : l j ≤ l i) :
    lag x a v l j ≤ lag x a v l i := by
  simp only [lag,hi,hj,↓reduceIte]
  exact max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) ha.le)

theorem pair_price (hi : i ≠ x) (hj : j ≠ x) :
    L (price x a v l) i j = min v (a + L l i j) := by
  rcases le_total (l i) (l j) with e|e
  · rw [L,max_eq_right (price_mono hj hi e),L,max_eq_right e]
    simp [price,hj]
  rw [L,max_eq_left (price_mono hi hj e),L,max_eq_left e]
  simp [price,hi]

theorem update (hi : i ≠ x) (hj : j ≠ x) (ha : 0 < a) :
    L (price x a v l) i j =
    L l i j + a * (1 - max (lag x a v l i) (lag x a v l j)) := by
  have e : max (lag x a v l i) (lag x a v l j) = max 0 ((a + L l i j - v) / a) := by
    rcases le_total (l i) (l j) with e|e
    · rw [max_eq_right (lag_mono hj hi ha e),L,max_eq_right e]
      simp [lag,hj]
    rw [max_eq_left (lag_mono hi hj ha e),L,max_eq_left e]
    simp [lag,hi]
  rw [pair_price hi hj,e]
  rcases le_total v (a+L l i j) with h|h
  · rw [min_eq_left h,max_eq_right (div_nonneg (sub_nonneg.mpr h) ha.le)]
    field_simp
    ring
  rw [min_eq_right h,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha.le)]
  ring

theorem row_price (j : ℕ) : L (price x a v l) x j = v := by
  rw [L,price_top,max_eq_left (price_le ..)]

theorem price_total (hx : x ∉ s) (g : Good s c l) (hf : Fills s c l x v) :
    charge (insert x s) c (price x (c x) v l) = J c (insert x s) := by
  let b := price x (c x) v l
  have row : (∑ i ∈ insert x s, w c x i * L b x i) =
      c x * D c (insert x s) * v := by
    simp only [b,row_price,w,← sum_mul,← mul_sum,D]
  have old : charge s c b + rebate s c l (c x) v = J c s + W c s * c x := by
    rw [← g.balance,← mass_w,← mass_scale]
    unfold charge rebate
    rw [← mass_add,← mass_add]
    apply mass_eq
    intro i hi j hj
    have q : i ≠ x := fun h => hx (h ▸ hi)
    have r : j ≠ x := fun h => hx (h ▸ hj)
    unfold b
    rw [pair_price q r]
    rcases le_total v (c x + L l i j) with e|e
    · rw [min_eq_left e,max_eq_right (sub_nonneg.mpr e)]
      ring
    rw [min_eq_right e,max_eq_left (sub_nonpos.mpr e)]
    ring
  change charge (insert x s) c b = _
  rw [charge,mass_insert hx (fun i _ => by simp only [w,L,mul_comm (c i) (c x),max_comm (b i) (b x)]),row,J_insert hx]
  change charge s c b + _ = _
  unfold Fills rowBill at hf
  linarith only [old,hf]

end PairSearch
end

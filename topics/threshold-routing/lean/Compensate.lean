import Decrease
import Profile

noncomputable section
namespace Routing.System
variable (M : System)

def X (D : ℝ) (v : Table) (i j : ℕ) :=
  if i < M.a then A v i j - M.T D j
  else if j < M.b then M.P - M.q + B v i j - M.T D j
  else M.P - M.r

def src (D : ℝ) (v : Table) (j : ℕ) :=
  (1+D)*(M.P-M.q) + M.a*(M.P-M.q-G v (M.a-1) j)
    - M.h * M.inc D j - M.remn D j +
      (if j+1 < M.b then 0 else M.l*(M.r-M.q))

variable {M} {D g : ℝ} {v : Table}

/-- The comparison at the right boundary grows as B fills. -/
theorem source_order (hD : 0 ≤ D) (e : M.Bellman D g v) (ha : 0 < M.a)
    (j k) (h : j ≤ k) (hk : k < M.b) : M.src D v j ≤ M.src D v k := by
  rcases h.eq_or_lt with he | he
  · rw [he]
  have dec := G_dec hD e (i := M.a-1) (by omega) h hk
  have q := mul_le_mul_of_nonneg_left dec (Nat.cast_nonneg (α := ℝ) M.a)
  have w := mul_le_mul_of_nonneg_left (inc_dec hD h hk.le) M.h0
  have p := mul_nonneg M.l0 (sub_nonneg.mpr M.qr.le)
  unfold src
  rw [remn_eq D hk.le (by omega), ite_eq_left (show j+1 < M.b by omega)]
  split <;> linarith only [q,w,p,remn_nn hD (h.trans hk.le)]

theorem tprev (D : ℝ) {j} (hj : j ≤ M.b) :
    (j:ℝ)*M.T D (j-1) = j*(M.T D j + M.inc D (j-1)) := by
  cases j with
  | zero => simp
  | succ j => rw [Nat.succ_sub_one, (profile_step D (j := j) hj).1]

theorem Xhigh (D : ℝ) (v : Table) {i j} (hi : i < M.a) (hj : j ≤ M.b) :
    A (M.high v) i j = M.X D v (i+1) j + M.T D j := by
  unfold X A high
  rw [ite_eq_left hi]
  by_cases h : i+1 < M.a
  · simp only [ite_eq_left h]
    ring
  simp only [ite_eq_right h]
  rcases hj.eq_or_lt with e | e
  · subst j
    simp only [lt_self_iff_false, ite_false, T_last]
    ring
  simp only [ite_eq_left e, B]
  ring

def m (x : ℝ) := max (-x) 0

def combined (x y : ℝ) := x + m x - m y

theorem at_top (D : ℝ) (v : Table) (M : System) (i : ℕ) :
    M.forced v i M.b = v i M.b + m (M.X D v i M.b) := by
  simp only [forced, X, T_last, lt_self_iff_false, ite_false, m, A]
  split
  · by_cases h : v i M.b ≤ M.r + v (i+1) M.b
    · rw [max_eq_right h, max_eq_left (by linarith only [h] :
        0 ≤ -(v i M.b - v (i+1) M.b - M.r))]
      ring
    rw [max_eq_left (le_of_not_ge h), max_eq_right (by linarith only [le_of_not_ge h] :
        -(v i M.b - v (i+1) M.b - M.r) ≤ 0), add_zero]
  rw [max_eq_right (by linarith only [M.rp] : -(M.P - M.r) ≤ 0), add_zero]

def lowX (M : System) (D : ℝ) (v : Table) (i j : ℕ) :=
  if j < M.b then M.X D v i (j+1)
  else combined (M.X D v i j) (M.X D v (i+1) j)

theorem Xlow (D : ℝ) (v : Table) {i j} (hi : i < M.a) (hj : j ≤ M.b) :
    A (M.forced v) i j = M.lowX D v i j + (M.T D j - M.inc D j) := by
  rcases hj.eq_or_lt with e | e
  · subst j
    unfold A lowX combined
    rw [at_top D, at_top D, ite_eq_right (lt_irrefl _), inc_last]
    have y : M.X D v i M.b = A v i M.b - M.T D M.b := by rw [X, ite_eq_left hi]
    unfold A at y
    linarith only [y]
  unfold lowX
  rw [ite_eq_left e]
  simp only [X, A, forced, ite_eq_left hi, ite_eq_left e, (profile_step D e).1]
  ring

theorem Xinterior (e : M.Bellman D g v) {i j} (hi : i < M.a) (hj : j ≤ M.b) :
    M.lhs D (M.X D v) i j =
      M.h*M.X D v (i+1) j + M.l * M.lowX D v i j - M.remn D j := by
  have p := horizontal e hi hj
  rw [Xhigh D v hi hj, Xlow D v hi hj] at p
  have sub (k l) (hk : k < M.a) : A v k l = M.X D v k l + M.T D l := by
    rw [X, ite_eq_left hk, sub_add_cancel]
  unfold lhs at p
  rw [sub i j hi, sub (i-1) j (by omega), sub i (j-1) hi] at p
  unfold lhs remn
  linarith only [p,tprev D hj]

theorem combined_lo {x y : ℝ} (h : x ≤ y) : x ≤ combined x y := by
  unfold combined
  have p : m y ≤ m x := max_le_max (neg_le_neg h) le_rfl
  linarith only [p]

theorem combined_hi {x y : ℝ} (h : y ≤ x) : combined x y ≤ x := by
  unfold combined
  have p : m x ≤ m y := max_le_max (neg_le_neg h) le_rfl
  linarith only [p]

end Routing.System
end

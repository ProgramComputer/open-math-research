import NShift

/-!
Keep the minimizer fixed. Translate all three queried inputs by the same
vector. At the output, subtract the same multiple of the old gradient from
both the position and the gradient. This preserves their difference.
-/

noncomputable section
namespace Stationarity
open Average

variable {d : ℕ} {x g : ℕ → V d} {v : ℕ → ℝ} {σ : Fin 4 → ℝ}

def px (x g : ℕ → V d) (w : V d) (a : ℝ) (i : ℕ) : V d :=
  if i < 3 then x i - w else if i = 3 then x 3 - a • g 3 else 0

def pg (g : ℕ → V d) (a : ℝ) (i : ℕ) : V d :=
  if i < 3 then g i else if i = 3 then (1-a) • g 3 else 0

def u (k : V d) (f : ℝ) : ℝ := f - Average.sq k/2

def pv (g : ℕ → V d) (v : ℕ → ℝ) (w : V d) (a b : ℝ) (i : ℕ) : ℝ :=
  if i < 3 then v i - dot (g 3) w - (a * u (g 3) (v 3) + b)
  else if i = 3 then (1-a) * u (g 3) (v 3) + (1-a)^2 * Average.sq (g 3)/2
  else 0

lemma corrected (p : History x g) (σ : Fin 4 → ℝ) :
    Plan σ (px x g (shift σ g) (time σ/20)) (pg g (time σ/20)) := by
  constructor
  · simp [pg]
  · simp [px,pg,p.one,sub_right_comm]
  · simp [px,pg,p.two,sub_right_comm]
  · funext j
    simp [px,pg,p.three,shift,drift]
    ring
  · simp [px]

/-- All assumptions needed to transfer the comparisons, isolated from the
particular way the bounds on the gradients were proved. -/
structure Repair (x g : ℕ → V d) (v : ℕ → ℝ) (w : V d) (a b : ℝ) : Prop where
  high : High x g v
  an : 0 ≤ a
  al : a ≤ 1
  bn : 0 ≤ b
  price : b ≤ Average.sq (g 3) - dot (g 3) w
  cost : b ≤ a * (Average.sq (g 3) - dot (g 3) w)
  deficit : ∀ i : ℕ, i < 3 → dot (g i - g 3) w ≤ b

namespace Repair
variable {w : V d} {a b : ℝ} (z : Repair x g v w a b)
include z

lemma u0 : 0 ≤ u (g 3) (v 3) := by
  have l := z.high.model.pair 3 4 (by decide) (by decide)
  simp only [C,z.high.run.grad,z.high.zero,sub_zero,dz,zero_add] at l
  exact sub_nonneg.mpr l

lemma toOut (i : ℕ) (hi : i < 3) :
    C (g i) ((1-a) • g 3) (x i-w) (x 3-a • g 3) ≤
    v i - dot (g 3) w - (a*u (g 3) (v 3)+b) -
      ((1-a)*u (g 3) (v 3) + (1-a)^2*Average.sq (g 3)/2) := by
  have l := z.high.model.pair i 3 (by omega) (by decide)
  have h := mul_le_mul_of_nonneg_left (z.high.lift i hi) z.an
  have k := z.cost
  simp only [u,C,Average.sq,sd,md,dc] at l h k ⊢
  linarith only [l,h,k]

lemma fromOut (j : ℕ) (hj : j < 3) :
    C ((1-a) • g 3) (g j) (x 3-a • g 3) (x j-w) ≤
    (1-a)*u (g 3) (v 3)+(1-a)^2*Average.sq (g 3)/2 -
      (v j - dot (g 3) w - (a*u (g 3) (v 3)+b)) := by
  have l := z.high.model.pair 3 j (by decide) (by omega)
  have k := z.deficit j hj
  simp only [u,C,Average.sq,sd,md,dc] at l k ⊢
  linarith only [l,k]

lemma toZero (i : ℕ) (hi : i < 3) :
    C (g i) 0 (x i-w) 0 ≤ v i - dot (g 3) w - (a*u (g 3) (v 3)+b) - 0 := by
  have l := z.high.model.pair i 3 (by omega) (by decide)
  have h := z.high.lift i hi
  have k := z.price
  have m := mul_nonneg (sub_nonneg.mpr z.al) z.u0
  simp only [u,C,sub_zero,zd,Average.sq,sd,dc] at l h k m ⊢
  linarith only [l,h,k,m]

lemma fromZero (j : ℕ) (hj : j < 3) :
    C 0 (g j) 0 (x j-w) ≤ 0 - (v j - dot (g 3) w - (a*u (g 3) (v 3)+b)) := by
  have l := z.high.model.pair 4 j (by decide) (by omega)
  rw [z.high.run.origin,z.high.run.grad,z.high.zero] at l
  have k := z.deficit j hj
  have m := mul_nonneg z.an z.u0
  simp only [C,sd,dc] at l k ⊢
  linarith only [l,k,m]

lemma outZero :
    C ((1-a) • g 3) 0 (x 3-a • g 3) 0 ≤
      (1-a)*u (g 3) (v 3)+(1-a)^2*Average.sq (g 3)/2 - 0 := by
  have k := mul_nonneg (sub_nonneg.mpr z.al) z.u0
  simp only [C,dz,sub_zero,Average.sq,dm,md] at k ⊢
  linarith only [k]

lemma zeroOut :
    C 0 ((1-a) • g 3) 0 (x 3-a • g 3) ≤
      0 - ((1-a)*u (g 3) (v 3)+(1-a)^2*Average.sq (g 3)/2) := by
  have l := z.high.model.pair 4 3 (by decide) (by decide)
  rw [z.high.run.origin,z.high.run.grad,z.high.zero] at l
  have k := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr z.al)
  simp only [C,u,Average.sq,sd,md,dc,zd] at k ⊢
  linarith only [k]

theorem repaired : Data (px x g w a) (pg g a) (pv g v w a b) := by
  intro i j
  generalize hi : i.val = m
  generalize hj : j.val = n
  have i0 : m < 3 ∨ m = 3 ∨ m = 4 := by omega
  have j0 : n < 3 ∨ n = 3 ∨ n = 4 := by omega
  clear hi hj
  rcases i0 with h|rfl|rfl <;> rcases j0 with k|rfl|rfl
  · simp only [px,pg,pv,ite_eq_left h,ite_eq_left k,C,sub_sub_sub_cancel_right]
    exact z.high.model.pair m n (by omega) (by omega)
  · simpa [px,pg,pv,h] using z.toOut m h
  · simpa [px,pg,pv,h] using z.toZero m h
  · simpa [px,pg,pv,k] using z.fromOut n k
  · simp [C,Average.sq,zd]
  · simpa [px,pg,pv] using z.outZero
  · simpa [px,pg,pv,k] using z.fromZero n k
  · simpa [px,pg,pv] using z.zeroOut
  · simp [C,Average.sq,zd]

end Repair

theorem High.valid (r : High x g v) (hs : Simplex σ) (hq : time σ ≤ q) :
    Repair x g v (shift σ g) (time σ/20) (11/10000 * time σ) := by
  have hq' : time σ ≤ 3/40 := hq
  exact ⟨r,by linarith only [time_nn hs],by linarith only [hq'],
    by linarith only [time_nn hs],by linarith only [r.base, r.cost hs 3 (by decide), hq'],
    r.reserve hs hq, r.deficit hs⟩

end Stationarity

import NGlobal
import NUpper

/-! The certificate controls how far gradients on bad runs can move.
All three steps lie in [1,2], so the squared gradient norms decrease. -/
noncomputable section
namespace Stationarity
open Average

variable {d : ℕ} {x g : ℕ → V d} {v : ℕ → ℝ}

lemma Data.coco (a : Data x g v) (i j : ℕ) (hi : i < 5) (hj : j < 5) :
    Average.sq (g i - g j) ≤ dot (g i - g j) (x i - x j) := by
  have l := a.pair i j hi hj
  have r := a.pair j i hj hi
  simp only [C, Average.sq, sd, dc] at l r ⊢
  linarith only [l,r]

lemma Data.drop (a : Data x g v) (i : ℕ) (hi : i < 3)
    {t : ℝ} (h0 : 0 < t) (h2 : t ≤ 2)
    (step : x (i+1) = x i - t • g i) :
    Average.sq (g (i+1)) ≤ Average.sq (g i) := by
  have co := a.coco i (i+1) (by omega) (by omega)
  rw [step, sub_sub_cancel, md] at co
  have k := mul_le_mul_of_nonneg_right h2 (snn (g i - g (i+1)))
  apply le_of_mul_le_mul_left _ h0
  simp only [Average.sq, sd, dc] at co k ⊢
  linarith only [k,co]

lemma slopes (p : History x g) (a : Data x g v) :
    ∀ i : ℕ, i < 3 → Average.sq (g 3) ≤ Average.sq (g i) ∧
                        Average.sq (g i) ≤ Average.sq (g 0) := by
  have c0 := a.drop 0 (by decide) (t:=14/9) (by norm_num) (by norm_num) p.one
  have c1 := a.drop 1 (by decide) (t:=11/6) (by norm_num) (by norm_num) p.two
  have c2 := a.drop 2 (by decide) (t:=978/719) (by norm_num) (by norm_num) p.three
  norm_num at c0 c1 c2
  intro i hi
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases e with rfl|rfl|rfl <;> constructor <;> linarith only [c0,c1,c2]

lemma estimate (p : History x g) (a : Data x g v)
    (ini : Average.sq (x 0) ≤ 1) :
    Average.sq (g 3) ≤ B + tilt*eps ∧ (B < Average.sq (g 3) → E g ≤ eps) := by
  have l := Stationarity.upper p a
  have t : 0 < tilt := by norm_num [tilt]
  have hB : 0 ≤ B + tilt*eps := by norm_num [B,D,eps,tilt]
  have hz : 0 ≤ E g := by
    unfold E
    linarith only [(slopes p a 0 (by decide)).1,
      snn (g 0 - g 3),snn (g 1 - g 3),snn (g 2 - g 3)]
  have r := mul_le_mul_of_nonneg_left ini hB
  constructor
  · linarith only [l,r,mul_nonneg t.le hz]
  · intro bad
    apply le_of_mul_le_mul_left _ t
    linarith only [bad,r,l]

structure High (x g : ℕ → V d) (v : ℕ → ℝ) : Prop where
  run : History x g
  model : Data x g v
  zero : v 4 = 0
  ini : Average.sq (x 0) ≤ 1
  large : B < Average.sq (g 3)

namespace High

variable (r : High x g v)
include r

lemma close : E g ≤ eps := (estimate r.run r.model r.ini).2 r.large
lemma top : Average.sq (g 3) ≤ 1/25 :=
  (estimate r.run r.model r.ini).1.trans (by norm_num [tilt,eps,B,D])
lemma base : (1:ℝ)/36 ≤ Average.sq (g 3) :=
  le_trans (by norm_num [B,D]) r.large.le

end High
end Stationarity

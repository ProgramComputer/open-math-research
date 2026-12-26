import NHigh

/-! A bad endpoint forces all three query gradients close to its gradient.
We need control along both the initial radius and a general output shift. -/
noncomputable section
namespace Stationarity
open Average
variable {d : ℕ} {x g : ℕ → V d} {v : ℕ → ℝ}

namespace High
variable (r : High x g v)
include r

lemma dif (i : ℕ) (hi : i < 3) :
    Average.sq (g 0) - Average.sq (g 3) + Average.sq (g i - g 3) ≤ (1:ℝ)/500 := by
  have c := r.close
  unfold E eps at c
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases e with rfl|rfl|rfl <;>
    linarith only [c, snn (g 0 - g 3), snn (g 1 - g 3), snn (g 2 - g 3)]

lemma small (i : ℕ) (hi : i ≤ 3) : Average.sq (g i) ≤ (1:ℝ)/20 := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
    linarith only [r.top]
  · linarith only [r.top,r.dif i h,snn (g i - g 3),(slopes r.run r.model i h).2]

lemma agree (i : ℕ) (hi : i < 3) :
    Average.sq (g 3) - 1/1000 ≤ dot (g 3) (g i) := by
  have a := r.dif i hi
  have b := (slopes r.run r.model i hi).1
  have c := (slopes r.run r.model 0 (by decide)).1
  simp only [Average.sq, sd, dc] at a b c ⊢
  linarith only [a,b,c]

lemma cross (i j : ℕ) (hi : i < 3) (hj : j ≤ 3) :
    dot (g i - g 3) (g j) ≤ (1:ℝ)/1000 := by
  have a : Average.sq (g 0) - Average.sq (g 3) + Average.sq (g j - g 3) ≤ (1:ℝ)/500 := by
    rcases hj.eq_or_lt with h|h
    · rw [h,sub_self,show Average.sq (0 : V d) = 0 from dz _]
      linarith only [r.dif 0 (by decide),snn (g 0 - g 3)]
    · exact r.dif j h
  have b := (slopes r.run r.model i hi).2
  have c := snn (g i - g j)
  simp only [Average.sq, sd, dc] at a b c ⊢
  linarith only [a,b,c]

lemma radial : (4:ℝ)/25 ≤ dot (x 0) (g 3) := by
  have c := r.model.coco 3 4 (by decide) (by decide)
  rw [r.run.origin, r.run.grad, sub_zero, sub_zero, r.run.three, r.run.two, r.run.one,
    sd, sd, sd, md, md, md, dc (g 3) (x 0)] at c
  have b := r.large
  norm_num [B,D] at b
  linarith only [b,c,r.agree 0 (by decide),r.agree 1 (by decide),r.agree 2 (by decide)]

lemma start (i : ℕ) (hi : i < 3) : (11:ℝ)/100 ≤ dot (x 0) (g i) := by
  have c := snn ((1/20:ℝ) • x 0 + (g i - g 3))
  have a : Average.sq (g i - g 3) ≤ (1:ℝ)/500 := by
    linarith only [r.dif i hi,(slopes r.run r.model 0 (by decide)).1]
  have b := r.ini
  have k := r.radial
  simp only [Average.sq, ad, sd, md, dc] at c a b k ⊢
  linarith only [a,b,c,k]

lemma lift (i : ℕ) (hi : i < 3) :
    Average.sq (g 3) ≤ dot (g 3) ((x i - g i) - (x 3 - g 3)) := by
  have a (j : ℕ) (hj : j < 3) : 0 ≤ dot (g 3) (g j) := by
    linarith only [r.agree j hj,r.base]
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases e with rfl|rfl|rfl <;>
    simp only [r.run.three,r.run.two,r.run.one,sd,md,Average.sq] <;>
    linarith only [a 0 (by decide), a 1 (by decide), a 2 (by decide)]

end High
end Stationarity

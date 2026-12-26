import VStep
import VEvenCert
import VOddCert

noncomputable section
namespace CellAverage

variable {i j m w : ℝ}

theorem vEvenStep (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : m = i+j)
    (hw : w ≤ vEN m i j/vED m i j) :
    w < (20*m-11)/(28*m) * (vH 4096 vEven (m-1) i (j-1) -
        vH 4096 vEven (m-1) (i-1) j) := by
  have h : 2 ≤ m := by linarith only [hi,hj,hm]
  have den : 0 < vED m i j := by
    unfold vED
    have a : 0 < 4*(m+i+1)^2-1 := by nlinarith only [h,hi]
    have b : 0 < i := by linarith only [hi]
    have c : 0 < j := by linarith only [hj]
    have d : 0 < m := by linarith only [h]
    positivity
  apply vScale_lt hw (by norm_num) (by linarith only [h]) hi hj
    (by linarith only [h]) (by linarith only [h]) den
  have t := vEvenPos (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)
  dsimp only at t
  rwa [sub_add_cancel,sub_add_cancel,← hm] at t

theorem vOddStep (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : m = i+j)
    (hw : w ≤ vON m i j/vOD m i j) :
    w < 3/4 * (vH 32 vOdd (m-1) i (j-1) -
        vH 32 vOdd (m-1) (i-1) j) := by
  have h : 2 ≤ m := by linarith only [hi,hj,hm]
  have den : 0 < vOD m i j := by
    unfold vOD
    have a : 0 < 4*(m+i)^2-1 := by nlinarith only [h,hi]
    have b : 0 < 2*i-1 := by linarith only [hi]
    have c : 0 < j := by linarith only [hj]
    have d : 0 < m := by linarith only [h]
    positivity
  apply vScale_lt hw (by norm_num) (by linarith only [h]) hi hj
    (by norm_num) (by norm_num) den
  have t := vOddPos (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)
  dsimp only at t
  rw [sub_add_cancel,sub_add_cancel,← hm] at t
  exact pos_of_mul_pos_left t (sq_nonneg _)

end CellAverage

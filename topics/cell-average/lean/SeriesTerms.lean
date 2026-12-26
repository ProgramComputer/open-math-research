import WaveTaylor
import SeriesTail

noncomputable section
namespace CellAverage
variable {n : ℕ} {K : ℝ} {f : RowFn} {v : ℝ}

def valueTerm (f : RowFn) (v : ℝ) (i : ℕ) := f (entry i)*v^i
def slopeTerm (f : RowFn) (v : ℝ) (i : ℕ) := f (entry i)*((i:ℝ)*v^(i-1))

theorem taylor_coeff (hf : RowDegree n f) (h : waveOde K f) (i : ℕ) :
    f (entry (i+1)) =
      -(1-(i:ℝ)*(i+3)/K) * f (entry i) / ((i+1:ℝ)*(i+2)) :=
  (eq_div_iff (by positivity)).mpr (by rw [mul_comm];exact taylor_rec hf h i)

theorem term_factor {i : ℕ} (lo : 6 ≤ i) (hi : i < n) (v0 : 0 ≤ v) (v6 : v ≤ 6) :
    let t := v*(1-(i:ℝ)*(i+3)/waveSize n)
    0 ≤ t ∧ t ≤ 6 := by
  have iv : (i:ℝ) < n := Nat.cast_lt.mpr hi
  have non : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have pos := non.trans_lt iv
  have z : 0 < waveSize n := by unfold waveSize; positivity
  have ms : (i:ℝ)*(i+3) ≤ waveSize n :=
    mul_le_mul iv.le (by linarith) (by positivity) pos.le
  have ge := sub_nonneg.mpr ((div_le_one z).mpr ms)
  exact ⟨mul_nonneg v0 ge,(mul_le_of_le_one_right v0 (sub_le_self _ (by positivity))).trans v6⟩

theorem value_factor (hf : RowDegree n f) (h : waveOde (waveSize n) f)
    (v0 : 0 ≤ v) (v6 : v ≤ 6) (i : ℕ) (lo : 6 ≤ i) (hi : i < n) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ valueTerm f v (i+1) = -(z*valueTerm f v i) := by
  obtain ⟨a,b⟩ := term_factor lo hi v0 v6
  have il : (6:ℝ) ≤ i := by exact_mod_cast lo
  refine ⟨_ / ((i+1:ℝ)*(i+2)), div_nonneg a (by positivity),
      (div_le_one (by positivity)).mpr (b.trans (by nlinarith)), ?_⟩
  unfold valueTerm
  rw [taylor_coeff hf h,pow_succ]
  ring

theorem slope_factor (hf : RowDegree n f) (h : waveOde (waveSize n) f)
    (v0 : 0 ≤ v) (v6 : v ≤ 6) (i : ℕ) (lo : 6 ≤ i) (hi : i < n) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ slopeTerm f v (i+1) = -(z*slopeTerm f v i) := by
  obtain ⟨a,b⟩ := term_factor lo hi v0 v6
  have il : (6:ℝ) ≤ i := by exact_mod_cast lo
  have ip : (0:ℝ) < i := by linarith
  refine ⟨_ / ((i:ℝ)*(i+2)), div_nonneg a (by positivity),
      (div_le_one (by positivity)).mpr (b.trans (by nlinarith)), ?_⟩
  unfold slopeTerm
  rw [taylor_coeff hf h,Nat.cast_succ,Nat.add_sub_cancel]
  nth_rw 1 [show v^i=v^(i-1)*v by rw [←pow_succ,show i-1+1=i by omega]]
  field_simp

end CellAverage

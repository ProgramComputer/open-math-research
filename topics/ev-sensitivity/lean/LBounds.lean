import LFamily

/-! The first derivatives of the two input paths agree. Explicit second-order
estimates give a pair in any specified ball without any asymptotic assumptions. -/
noncomputable section
namespace Sens
set_option maxHeartbeats 1500000

def ratio : ℝ := 4838/4847
def center : Four := ⟨9/2,20,324/25,324/25⟩
def first (t : ℝ) := people (9/100) t
def second (t : ℝ) := people (17/200) (ratio*t)

theorem closer {t : ℝ} (h : Small t) : Small (ratio*t) := by
  rw [Small, abs_mul, show |ratio| = ratio from abs_of_pos (by unfold ratio; norm_num)]
  exact (mul_le_of_le_one_left (abs_nonneg t) (by unfold ratio; norm_num)).trans h

theorem power {t : ℝ} (h : Small t) (n : ℕ) (hn : 2 ≤ n) :
    -(t^2) ≤ t^n ∧ t^n ≤ t^2 := by
  apply abs_le.mp
  rw [abs_pow, ← sq_abs t]
  exact pow_le_pow_of_le_one (abs_nonneg _) (le_trans h (by norm_num)) hn

def linear (t : ℝ) := 324/25 - (36/25)*(4838/100)*t

theorem residual {t : ℝ} (h : Small t) :
    |count (9/100) t - linear t| ≤ 500*t^2 ∧
    |count (17/200) (ratio*t) - linear t| ≤ 500*t^2 := by
  obtain ⟨a,b⟩ := power h 3 (by decide)
  obtain ⟨c,d⟩ := power h 4 (by decide)
  obtain ⟨e,f⟩ := power h 5 (by decide)
  obtain ⟨g,i⟩ := power h 6 (by decide)
  have j := sq_nonneg t
  unfold count leaf price linear ratio
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem estimate {t : ℝ} (h : Small t) :
    dist (first t) center ≤ 200*|t| ∧ dist (second t) center ≤ 200*|t| ∧
    dist (first t) (second t) ≤ 2010*t^2 := by
  obtain ⟨a,b⟩ := residual h
  obtain ⟨c,d⟩ := residual h.neg
  rw [mul_neg, show (-t)^2 = t^2 by ring] at d
  rw [show (-t)^2 = t^2 by ring] at c
  have h1 := abs_le.mp a
  have h2 := abs_le.mp b
  have h3 := abs_le.mp c
  have h4 := abs_le.mp d
  have p : t^2 ≤ |t|/100 := by
    have hm := mul_le_mul_of_nonneg_right h (abs_nonneg t)
    rw [← sq, sq_abs] at hm
    linarith
  have u := le_abs_self t
  have v := neg_le_abs t
  have w := sq_nonneg t
  unfold linear at h1 h2 h3 h4
  have leafBound (x y : ℝ)
      (hx : -(500*t^2) ≤ x-linear t ∧ x-linear t ≤ 500*t^2)
      (hy : -(500*t^2) ≤ y-linear (-t) ∧ y-linear (-t) ≤ 500*t^2) :
      |x-324/25| ≤ 80*|t| ∧ |y-324/25| ≤ 80*|t| := by
    unfold linear at hx hy
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [hx,hy,p,u,v]
  obtain ⟨e,f⟩ := leafBound _ _ h1 h3
  obtain ⟨g,i⟩ := leafBound _ _ h2 h4
  have j : |count (9/100) t-count (17/200) (ratio*t)| ≤ 1000*t^2 :=
    abs_le.mpr ⟨by linarith only [h1,h2], by linarith only [h1,h2]⟩
  have k : |count (9/100) (-t)-count (17/200) (-(ratio*t))| ≤ 1000*t^2 :=
    abs_le.mpr ⟨by linarith only [h3,h4], by linarith only [h3,h4]⟩
  have q : |9/2+8*t^2-9/2| ≤ 8*t^2 := abs_le.mpr ⟨by linarith only [w],by linarith only [w]⟩
  have r : |9/2+8*(ratio*t)^2-9/2| ≤ 8*t^2 := by
    unfold ratio
    exact abs_le.mpr ⟨by linarith only [w],by linarith only [w]⟩
  have s : |9/2+8*t^2-(9/2+8*(ratio*t)^2)| ≤ 8*t^2 := by
    unfold ratio
    exact abs_le.mpr ⟨by linarith only [w],by linarith only [w]⟩
  simp only [first, second, dist, center, people, sub_self, abs_zero]
  exact ⟨by linarith only [q,e,f,p,w],by linarith only [r,g,i,p,w],
    by linarith only [s,j,k,w]⟩

theorem separation (t : ℝ) (ht : 0 < t) :
    t/10 < dist (loads t) (loads (ratio*t)) := by
  have h := neg_le_abs ((loads t).c-(loads (ratio*t)).c)
  have k := le_abs_self ((loads t).d-(loads (ratio*t)).d)
  have p := abs_nonneg ((loads t).a-(loads (ratio*t)).a)
  have q := abs_nonneg ((loads t).b-(loads (ratio*t)).b)
  simp only [dist, loads, leaf, ratio] at h k p q ⊢
  linarith only [ht,h,k,p,q]

end Sens

import ERoot

/-! Difference quotients for the utility and its first derivative. -/
noncomputable section
namespace EV

private theorem quotients {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hne : t^2 - s^2 ≠ 0) :
    (2*t - 2*s)/(t^2-s^2) - 1/s = (s^2-t^2)/(s*(t+s)^2) ∧
    (1/t - 1/s)/(t^2-s^2) - (-1/(2*s^3)) =
      (t^2-s^2)*(t+2*s)/(2*s^3*t*(t+s)^2) := by
  have h := add_pos ht hs
  constructor <;> field_simp <;> ring

private theorem nearby {x y : ℝ} (hx : 0 < x) (hne : 0 < |y-x|) (h : |y-x| < x/2) :
    0 < root y ∧ root x ≤ 2 * root y ∧
    (utility y - utility x)/(y-x) - slope x = (x-y)/(root x*(root y+root x)^2) ∧
    (slope y - slope x)/(y-x) - (-1/(2*root x^3)) =
      (y-x)*(root y+2*root x)/(2*root x^3*root y*(root y+root x)^2) := by
  have hi := (abs_sub_lt_iff.mp h).2
  have hy : 0 < y := by linarith
  have ht := root_pos hy
  have sx := (root_spec hx.le).2
  have sy := (root_spec hy.le).2
  have hn : root y ^ 2 - root x ^ 2 ≠ 0 := by rw [sy,sx]; exact abs_pos.mp hne
  have w := quotients (root_pos hx) ht hn
  rw [sy, sx] at w
  exact ⟨ht, le_of_sq_le_sq (by nlinarith) (by linarith), w⟩

theorem first_derivative (x : ℝ) (hx : 0 < x) : Deriv utility x (slope x) := by
  intro ε he
  have hs := root_pos hx
  refine ⟨min (x/2) (ε * root x^3),
    lt_min (by linarith) (mul_pos he (pow_pos hs _)), ?_⟩
  intro y hn hy
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hy
  obtain ⟨ht,_,h,_⟩ := nearby hx hn h1
  have hp := mul_pos hs (pow_pos (add_pos ht hs) 2)
  rw [h, abs_div, abs_of_pos hp, abs_sub_comm, div_lt_iff₀ hp]
  apply h2.trans_le
  apply mul_le_mul_of_nonneg_left _ he.le
  calc
    _ = root x * root x^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hs.le

theorem second_derivative (x : ℝ) (hx : 0 < x) : Deriv slope x (-1/(2*root x^3)) := by
  intro ε he
  have hs := root_pos hx
  refine ⟨min (x/2) (ε * root x^5/3),
    lt_min (by linarith) (div_pos (mul_pos he (pow_pos hs _)) (by norm_num)), ?_⟩
  intro y hn hy
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hy
  obtain ⟨ht,hl,_,h⟩ := nearby hx hn h1
  have hp := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2)
    (pow_pos hs 3)) ht) (pow_pos (add_pos ht hs) 2)
  have hw : 0 < root y + 2 * root x := by linarith
  rw [h, abs_div, abs_of_pos hp, abs_mul, abs_of_pos hw, div_lt_iff₀ hp]
  calc
    _ < ε * root x^5/3 * (root y + 2*root x) := mul_lt_mul_of_pos_right h2 hw
    _ ≤ ε * root x^5/3 * (6*root y) := mul_le_mul_of_nonneg_left (by linarith)
        (div_pos (mul_pos he (pow_pos hs _)) (by norm_num)).le
    _ = ε * (2*root x^3*root y) * root x^2 := by ring
    _ ≤ ε * (2*root x^3*root y) * (root y+root x)^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (mul_pos he (mul_pos
        (mul_pos (by norm_num) (pow_pos hs _)) ht)).le
    _ = _ := by ring

theorem admissible : Admissible utility := by
  refine ⟨increase, concavity, slope, fun x => -1/(2*root x^3),
    first_derivative, second_derivative, ?_⟩
  intro M
  have hp : 0 < |M|+1 := by linarith [abs_nonneg M]
  have hq := one_div_pos.mpr hp
  refine ⟨(1/(|M|+1))^2, pow_pos hq 2, ?_⟩
  intro x hx hi
  have hw : root x < 1/(|M|+1) := lt_of_pow_lt_pow_left₀ 2 hq.le
    (by rwa [(root_spec hx.le).2])
  apply lt_trans _ (one_div_lt_one_div_of_lt (root_pos hx) hw)
  rw [one_div_one_div]
  linarith [le_abs_self M]

end EV

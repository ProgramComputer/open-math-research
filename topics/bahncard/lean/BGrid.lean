import BTrap

/-! Exact grid events, including rejection before the switch. -/
noncomputable section
namespace Card
variable {m : Market} {l x y : ℝ} {n j k : ℕ}

def gridRoot (m : Market) (n j : ℕ) := 1 / coefficient m n j

lemma factor_growth (hn : 0 < n) (k : ℕ) :
    1 + k/(n:ℝ) ≤ factor n ^ k := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_add_one]
    have f1 := mul_le_mul_of_nonneg_right ih (fac_pos hn).le
    apply le_trans _ f1
    rw [factor,add_div]
    linarith [mul_nonneg (show (0:ℝ) ≤ k/n by positivity) (show (0:ℝ) ≤ 1/n by positivity)]

lemma coeff_gt (m : Market) (hn : 0 < n) (nj : n ≤ j) : 1 < coefficient m n j := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (1:ℝ) ≤ j/n := (le_div_iff₀ hp).mpr (by
    simpa using (Nat.cast_le (α := ℝ)).mpr nj)
  unfold coefficient
  linarith [m.bp,factor_growth hn j]

lemma root_int (m : Market) (hn : 0 < n) (nj : n ≤ j) :
    Interior (gridRoot m n j) := by
  have gt := coeff_gt m hn nj
  have hp := zero_lt_one.trans gt
  exact ⟨div_pos zero_lt_one hp,(div_lt_iff₀ hp).mpr (by linarith)⟩

lemma grid_eq (m : Market) (l : ℝ) (_hn : 0 < n) (kj : k ≤ j) :
    grid m n j l k = (factor n^k-1)*l := by
  induction k with
  | zero => simp [grid]
  | succ k ih =>
    have lt : k < j := kj
    rw [grid]
    simp only [ite_eq_left lt,ih lt.le,pow_succ]
    unfold factor
    ring

lemma grid_gap (m : Market) (l : ℝ) (hn : 0 < n) (j : ℕ) :
    gridSignal m n j l = coefficient m n j * l - 1 := by
  rw [gridSignal,grid_eq m l hn le_rfl,coefficient]
  ring

lemma grid_iter (m : Market) (l : ℝ) (n j k : ℕ) :
    grid m n j l (j+k) - 1 + m.b*l = factor n^k * gridSignal m n j l := by
  induction k with
  | zero => simp [gridSignal]
  | succ k ih =>
    rw [← Nat.add_assoc,pow_succ,mul_right_comm,← ih,grid]
    simp only [ite_eq_right (Nat.le_add_right j k).not_gt]
    unfold factor
    ring

lemma after_nonneg (m : Market) (hn : 0 < n) (ok : 0 ≤ gridSignal m n j l)
    (jk : j ≤ k) : 0 ≤ grid m n j l k-1+m.b*l := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le jk
  rw [grid_iter]
  exact mul_nonneg (pow_nonneg (fac_pos hn).le _) ok

lemma pre_increases (m : Market) (hn : 0 < n) (hl : Interior l) (kj : k ≤ j) :
    grid m n j l k ≤ grid m n j l j := by
  rw [grid_eq m l hn kj,grid_eq m l hn le_rfl]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_right (pow_le_pow_right₀ (fac_gt hn).le kj) _) hl.1.le

lemma grid_over (m : Market) (hn : 0 < n) (hl : Interior l) (j : ℕ) :
    (∃ k, 1 < grid m n j l k) ↔ 0 < gridSignal m n j l := by
  constructor
  · rintro ⟨k,hk⟩
    have hp := mul_pos m.bp hl.1
    rcases le_total k j with le|le
    · unfold gridSignal
      linarith [pre_increases m hn hl le]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have eq := grid_iter m l n j d
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (fac_pos hn).le d) h]
  intro gt
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (m.b*l/gridSignal m n j l) (fac_gt hn)
  exact ⟨j+k,by linarith [(div_lt_iff₀ gt).mp hk,grid_iter m l n j k]⟩

lemma grid_drop (m : Market) (hn : 0 < n) (hl : Interior l) (j : ℕ) :
    (∃ k, grid m n j l (k+1) < grid m n j l k) ↔ gridSignal m n j l < 0 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · rintro ⟨k,hk⟩
    by_contra! h
    rw [grid] at hk
    apply hk.not_ge
    apply le_add_of_nonneg_right
    apply div_nonneg _ hp.le
    split
    · rename_i e
      rw [grid_eq m l hn e.le]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr
        (one_le_pow₀ (fac_gt hn).le)) hl.1.le) hl.1.le
    · rename_i e
      exact after_nonneg m hn h (not_lt.mp e)
  intro h
  refine ⟨j,?_⟩
  rw [grid]
  simp only [ite_eq_right (lt_irrefl j)]
  exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos h hp)

lemma coeff_inv (m : Market) (hn : 0 < n) (nj : n ≤ j) :
    coefficient m n j * gridRoot m n j = 1 :=
  mul_div_cancel₀ 1 (zero_lt_one.trans (coeff_gt m hn nj)).ne'

lemma grid_at (m : Market) (hn : 0 < n) (nj : n ≤ j) : GridAt m n j (gridRoot m n j) := by
  have c := zero_lt_one.trans (coeff_gt m hn nj)
  have id := coeff_inv m hn nj
  have pos := root_int m hn nj
  refine ⟨pos,Signs.converge ?_ pos,?_⟩
  · intro l _
    rw [grid_gap m l hn]
    constructor
    · rw [sub_nonpos]
      conv_rhs => rw [← mul_le_mul_iff_right₀ c,id]
    · rw [sub_nonneg]
      conv_rhs => rw [← mul_le_mul_iff_right₀ c,id]
  · intro l hl
    rw [grid_over m hn hl j,grid_drop m hn hl j,grid_gap m l hn]
    refine ⟨?_,?_,?_⟩
    · rw [sub_pos]
      conv_rhs => rw [← mul_lt_mul_iff_right₀ c,id]
    · rw [sub_neg]
      conv_rhs => rw [← mul_lt_mul_iff_right₀ c,id]
    · rw [sub_eq_zero]
      exact ⟨fun e => mul_left_cancel₀ c.ne' (e.trans id.symm),fun e => e.symm ▸ id⟩

lemma grid_dist (m : Market) (hn : 0 < n) :
    gridRoot m n n - gridRoot m n (n+1) < 2 / (n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := gridRoot m n n
  let b := gridRoot m n (n+1)
  have e1 : (factor n^n-1+m.b)*a = 1 := coeff_inv m hn le_rfl
  have e2 : coefficient m n (n+1)*b = 1 := coeff_inv m hn (Nat.le_succ _)
  have e3 : coefficient m n (n+1)*n = (factor n^n-1+m.b)*n + factor n^n := by
    rw [coefficient,pow_succ,show factor n ^ n * factor n = factor n^n*(1+1/(n:ℝ)) from rfl]
    field_simp
    ring
  have ee : (a-b)*n = factor n^n * a*b := by
    linarith only [congrArg (· * (a*(n:ℝ))) e2,congrArg (· * (b*(n:ℝ))) e1,
      congrArg (· * (a*b)) e3]
  have ha : Interior a := root_int m hn le_rfl
  have hb : Interior b := root_int m hn (Nat.le_succ _)
  have h1 : factor n^n*a < 2 := by linarith [ha.2,mul_pos m.bp ha.1]
  apply (lt_div_iff₀ hp).mpr
  change (a-b)*n < (2:ℝ)
  rw [ee]
  linarith [mul_lt_mul_of_pos_right h1 hb.1,hb.2]

theorem grid_search : GridClaim := by
  intro m p n hn
  obtain ⟨h,hh⟩ := safe_exists m
  obtain ⟨N,hw⟩ := horizon_exists m
  obtain ⟨x,R⟩ := root_exists m hh hw
  obtain ⟨r,H⟩ := R.steady
  obtain ⟨lo,hi⟩ := H.trap p hn
  refine ⟨x,gridRoot m n n,gridRoot m n (n+1),R.int,
    fun _ hc => optimal hc H.law R.int (fun _ ht => H.all_equal ht.le) H.top,
    grid_at m hn le_rfl,grid_at m hn (Nat.le_succ n),?_,?_,grid_dist m hn⟩
  · apply (mul_lt_mul_iff_right₀ (zero_lt_one.trans (coeff_gt m hn (Nat.le_succ n)))).mp
    rwa [coeff_inv m hn (Nat.le_succ n)]
  · apply (mul_lt_mul_iff_right₀ (zero_lt_one.trans (coeff_gt m hn le_rfl))).mp
    rwa [coeff_inv m hn le_rfl]

end Card

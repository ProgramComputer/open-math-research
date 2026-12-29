import Geometry

/-! Comparison by finite-horizon expected costs, with no recurrence assumption. -/
noncomputable section
namespace Monitor

def obs (b : Vec) (F : Vec → ℝ) := b.x * F A + b.y * F B + b.z * F C

lemma obs_upper {b : Vec} (hb : Valid b) {f : Vec → ℝ} {h : Vec} {t : ℝ}
    (ha : f A ≤ t + h.x) (hd : f B ≤ t + h.y) (hc : f C ≤ t + h.z) :
    obs b f ≤ t + dot b h := by
  have e : (b.x + b.y + b.z) * t = t := by rw [hb.2.2.2,one_mul]
  unfold obs dot
  linarith only [e, mul_le_mul_of_nonneg_left ha hb.1, mul_le_mul_of_nonneg_left hd hb.2.1,
    mul_le_mul_of_nonneg_left hc hb.2.2.1]

lemma obs_lower {b : Vec} (hb : Valid b) {f : Vec → ℝ} {h : Vec} {t : ℝ}
    (ha : t + h.x ≤ f A) (hd : t + h.y ≤ f B) (hc : t + h.z ≤ f C) :
    t + dot b h ≤ obs b f := by
  have e : (b.x + b.y + b.z) * t = t := by rw [hb.2.2.2,one_mul]
  unfold obs dot
  linarith only [e, mul_le_mul_of_nonneg_left ha hb.1, mul_le_mul_of_nonneg_left hd hb.2.1,
    mul_le_mul_of_nonneg_left hc hb.2.2.1]

def bell (p : ℝ) (h : Vec) (F : Vec → ℝ) (π : Policy) (b : Vec) :=
  H b + if π b then p + dot b h else F (advance b)

variable {p g K : ℝ} {h : Vec} {F : Vec → ℝ} {π : Policy}

lemma as_cost (n : ℕ) (b : Vec) :
    cost p π (n+1) b = H b +
      if π b then p + obs b (cost p π n) else cost p π n (advance b) := by
  simp only [cost,obs,add_assoc]

lemma upper_growth (init : ∀ b, Valid b → 0 ≤ K + F b)
    (ha : F A ≤ h.x) (hb : F B ≤ h.y) (hc : F C ≤ h.z)
    (step : ∀ b, Valid b → bell p h F π b ≤ g + F b)
    (n : ℕ) (b : Vec) (ok : Valid b) : cost p π n b ≤ (n : ℝ)*g + K + F b := by
  induction n generalizing b with
  | zero => simpa [cost] using init b ok
  | succ n ih =>
    have t := step b ok
    have u := obs_upper (h := h) (t := (n : ℝ)*g + K) (f := cost p π n) ok
      ((ih A av).trans (by linarith)) ((ih B bv).trans (by linarith))
      ((ih C cv).trans (by linarith))
    rw [as_cost,Nat.cast_succ]
    unfold bell at t
    split
    · rename_i he
      rw [ite_eq_left he] at t
      linarith only [t,u]
    · rename_i he
      rw [ite_eq_right he] at t
      linarith only [t,ih _ (advance_ok ok)]

lemma lower_growth (init : ∀ b, Valid b → K + F b ≤ 0)
    (ha : h.x ≤ F A) (hb : h.y ≤ F B) (hc : h.z ≤ F C)
    (step : ∀ b, Valid b → g + F b ≤ bell p h F π b)
    (n : ℕ) (b : Vec) (ok : Valid b) : (n : ℝ)*g + K + F b ≤ cost p π n b := by
  induction n generalizing b with
  | zero => simpa [cost] using init b ok
  | succ n ih =>
    have t := step b ok
    have u := obs_lower (h := h) (t := (n : ℝ)*g + K) (f := cost p π n) ok
      (le_trans (by linarith only [ha]) (ih A av)) (le_trans (by linarith only [hb]) (ih B bv))
      (le_trans (by linarith only [hc]) (ih C cv))
    rw [as_cost,Nat.cast_succ]
    unfold bell at t
    split
    · rename_i he
      rw [ite_eq_left he] at t
      linarith only [t,u]
    · rename_i he
      rw [ite_eq_right he] at t
      linarith only [t,ih _ (advance_ok ok)]

lemma small (s : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s ≤ (n : ℝ)*ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (s / ε)
  exact ⟨N,fun n hn => (div_le_iff₀ he).mp (hN.le.trans (by exact_mod_cast hn))⟩

lemma cap_of_growth {b : Vec} (u : ∀ n : ℕ, cost p π n b ≤ (n : ℝ)*g + K + F b) :
    Cap p π b g := by
  intro ε he
  obtain ⟨N,hN⟩ := small (K + F b) he
  refine ⟨N,fun n hn => ?_⟩
  linarith only [hN n hn,u n]

lemma exclude {b : Vec} {r : ℝ} (rg : g < r) (cap : Cap p π b g)
    (l : ∀ n : ℕ, (n : ℝ)*r + K + F b ≤ cost p π n b) : False := by
  have hp : 0 < (r-g)/2 := by linarith
  obtain ⟨N,hN⟩ := cap _ hp
  obtain ⟨M,hM⟩ := small (1 - K - F b) hp
  let n := max M N
  linarith only [hN n (le_max_right _ _),hM n (le_max_left _ _),l n]

end Monitor

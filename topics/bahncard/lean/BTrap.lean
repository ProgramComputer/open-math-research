import BSearch
import BEulerClaim

/-! Squeezing the continuous optimum between two finite products. -/
noncomputable section
namespace Card
variable {m : Market} {f : Fn} {l s t r x y : ℝ} {n i : ℕ}

lemma Steady.at_one (H : Steady m l f r) (p : m.p = 1) : r = 1 := by
  rcases H.late.eq_or_lt with e|e
  · exact e.symm
  have gt := H.shot.live 1 le_rfl e
  rw [p,sub_self,H.law.at0,min_self] at gt
  have eq := H.target
  rw [limit,p] at eq
  linarith [H.pre.strict _ _ zero_le_one e le_rfl]

lemma Steady.primitive (H : Steady m l f r) (p : m.p = 1) (ht : 0 ≤ t) (t1 : t ≤ 1) :
    f t = l*t + area f t := by
  have c : Cut m f t 1 := cut_one (by linarith [H.law.top t,H.law.nn (t-1)])
  have eq := H.all_equal ht 1 c
  rw [cost,budget_left _ _ t1,H.law.cum.area_zero _ (sub_nonpos.mpr t1),
    (cum_tail m H.law.cum).area_zero _ (sub_nonpos.mpr t1),p] at eq
  linarith

lemma Steady.step (H : Steady m l f r) (p : m.p = 1)
    (hs : 0 ≤ s) (st : s < t) (t1 : t ≤ 1) :
    (t-s)*(f s+l) < f t-f s ∧ f t-f s < (t-s)*(f t+l) := by
  let z := (s+t)/2
  have sz : s < z := by unfold z; linarith
  have zt : z < t := by unfold z; linarith
  have tr := t1.trans H.late
  have u := H.pre.strict _ _ hs sz (zt.le.trans tr)
  have v := H.pre.strict _ _ (hs.trans sz.le) zt tr
  have es := H.primitive p hs (st.le.trans t1)
  have et := H.primitive p (hs.trans st.le) t1
  constructor
  · linarith [H.law.cum.lower sz.le,H.law.cum.lower zt.le,
      mul_lt_mul_of_pos_left u (sub_pos.mpr zt)]
  · linarith [H.law.cum.upper sz.le,H.law.cum.upper zt.le,
      mul_lt_mul_of_pos_left v (sub_pos.mpr sz)]

def factor (n : ℕ) := 1+1/(n:ℝ)
def coefficient (m : Market) (n j : ℕ) := factor n ^ j - 1 + m.b

lemma fac_gt (hn : 0 < n) : 1 < factor n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  exact lt_add_of_pos_right _ (by positivity : (0:ℝ) < 1/n)

lemma fac_pos (hn : 0 < n) : 0 < factor n := zero_lt_one.trans (fac_gt hn)

lemma Steady.left_steps (H : Steady m l f r) (p : m.p = 1)
    (hn : 0 < n) (hi : i ≤ n) :
    factor n ^ i * l ≤ f (i/(n:ℝ)) + l ∧
    (0 < i → factor n ^ i * l < f (i/(n:ℝ)) + l) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  induction i with
  | zero => simp [H.law.at0]
  | succ i ih =>
    have prev := (ih (Nat.le_of_succ_le hi)).1
    have tn : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    have st : (i:ℝ)/n < (i+1:ℝ)/n := (div_lt_div_iff_of_pos_right hp).mpr (by linarith)
    have u := (H.step p (by positivity) st (by rw [div_le_iff₀ hp];linarith)).1
    rw [show (i+1:ℝ)/n - i/(n:ℝ) = 1/n by ring] at u
    have d := mul_le_mul_of_nonneg_left prev (fac_pos hn).le
    have key : factor n ^ (i+1)*l < f (((i+1:ℕ):ℝ)/n)+l := by
      rw [pow_succ,Nat.cast_add_one]
      unfold factor at *
      linarith
    exact ⟨key.le,fun _ => key⟩

lemma Steady.right_steps (H : Steady m l f r) (p : m.p = 1)
    (hn : 0 < n) (hi : i ≤ n+1) :
    f (i/((n:ℝ)+1)) + l ≤ factor n ^ i * l ∧
    (0 < i → f (i/((n:ℝ)+1)) + l < factor n ^ i * l) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp' : 0 < (n:ℝ)+1 := by linarith
  induction i with
  | zero => simp [H.law.at0]
  | succ i ih =>
    have prev := (ih (Nat.le_of_succ_le hi)).1
    have tn : (i:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast hi
    have st : (i:ℝ)/(n+1) < (i+1:ℝ)/(n+1) :=
      (div_lt_div_iff_of_pos_right hp').mpr (by linarith)
    have u := (H.step p (by positivity) st (by rw [div_le_iff₀ hp'];linarith)).2
    rw [show (i+1:ℝ)/(n+1) - i/((n:ℝ)+1) = 1/(n+1) by ring,div_mul_eq_mul_div,
      one_mul,lt_div_iff₀ hp'] at u
    have d := mul_le_mul_of_nonneg_left prev (fac_pos hn).le
    have key : f (((i+1:ℕ):ℝ)/(n+1))+l < factor n ^ (i+1)*l := by
      rw [pow_succ,Nat.cast_add_one]
      apply lt_of_lt_of_le _ (show factor n*(f ((i:ℝ)/(n+1))+l) ≤
        factor n ^ i * factor n * l by linarith)
      rw [factor]
      field_simp
      linarith
    exact ⟨key.le,fun _ => key⟩

lemma Steady.trap (H : Steady m l f r) (p : m.p = 1)
    (hn : 0 < n) : coefficient m n n * l < 1 ∧ 1 < coefficient m n (n+1)*l := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have left := (H.left_steps p hn le_rfl).2 hn
  have right := (H.right_steps p hn le_rfl).2 (Nat.zero_lt_succ n)
  rw [div_self hp.ne'] at left
  rw [Nat.cast_add_one, div_self (by linarith : (n:ℝ)+1 ≠ 0)] at right
  have et := H.target
  rw [H.at_one p,limit,p] at et
  unfold coefficient
  constructor <;> linarith

end Card

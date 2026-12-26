import GMoment

/-!
# The first contact has even degree

Move one root in the first grid interval to the origin. Odd degree
would then leave a second removable root below one. Both operations
preserve nonnegativity and zero moment by domination on the grid.
-/

noncomputable section
namespace Threshold
open Polynomial Filter

lemma Contact.dominated {r : ℝ} {d : ℕ} {F G : ℝ[X]} (hL : Admissible r d)
    (hF : Contact r F) (hd : F.natDegree ≤ d) (hn : G ≠ 0)
    (hdeg : G.natDegree ≤ d) (hg : Grid G)
    {c : ℝ} (hc : 0 < c) (hb : Grid (F - C c * G)) : Contact r G := by
  have h := hL _ ((natDegree_sub_le _ _).trans (max_le hd
    ((natDegree_C_mul_le _ _).trans hdeg))) hb
  simp only [moment0, U_sub, U_const_mul, eval_sub, eval_mul, eval_C] at h
  have hzero := hF.2.2
  unfold moment0 at hzero
  rw [hzero] at h
  exact ⟨hn, hg, le_antisymm (nonpos_of_mul_nonpos_right (sub_nonneg.mp h) hc) (hL _ hdeg hg)⟩

lemma Contact.dip {r : ℝ} {d : ℕ} {F : ℝ[X]} (hr : 0 < r) (hL : Admissible r d)
    (hF : Contact r F) (hd : F.natDegree ≤ d) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ F.eval x < 0 := by
  have hn : U r F ≠ 0 := by
    intro he
    exact hF.1 (by rw [← T_U r F, he]; simp [T])
  have h1 : 0 ≤ (U r F).eval 1 := by simpa using hL.shift hd hF.2.1 1
  obtain ⟨x,hx,hx',h⟩ := grid_cross hr zero_lt_one _ hn hF.2.2.le h1
  rw [T_U] at h
  refine ⟨x,hx.lt_of_ne ?_,hx'.lt_of_ne ?_,h⟩
  · rintro rfl
    exact h.not_ge (by simpa using hF.2.1 0)
  · rintro rfl
    exact h.not_ge (by simpa using hF.2.1 1)


private lemma move_root {r : ℝ} {d : ℕ} (hr : 0 < r) (hL : Admissible r d)
    {F : ℝ[X]} (hF : Contact r F) (hd : F.natDegree ≤ d) :
    ∃ H : ℝ[X], Contact r (X * H) ∧ (X * H).natDegree = F.natDegree := by
  obtain ⟨x,hx,hx1,hfx⟩ := hF.dip hr hL hd
  have hzero : 0 ≤ F.eval 0 := by simpa using hF.2.1 0
  obtain ⟨a,ha,hfa⟩ := intermediate_value_Icc' hx.le (grid_continuous F).continuousOn
    (show (0:ℝ) ∈ Set.Icc (F.eval x) (F.eval 0) from ⟨hfx.le,hzero⟩)
  have ha1 : a < 1 := ha.2.trans_lt hx1
  obtain ⟨H,hH⟩ := dvd_iff_isRoot.mpr (show F.IsRoot a from hfa)
  have hn : H ≠ 0 := fun h => hF.1 (by rw [hH,h,mul_zero])
  have he : (X * H).natDegree = F.natDegree := by
    rw [hH,natDegree_X_mul hn,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C,add_comm]
  have hp (i : ℕ) (hi : 1 ≤ (i:ℝ)) : 0 ≤ H.eval (i:ℝ) := by
    have h := hF.2.1 i
    rw [hH,eval_mul, eval_sub,eval_X,eval_C] at h
    exact nonneg_of_mul_nonneg_right h (sub_pos.mpr (ha1.trans_le hi))
  refine ⟨H, hF.dominated hL hd (mul_ne_zero X_ne_zero hn) (he.le.trans hd)
    ?_ (sub_pos.mpr ha1) ?_, he⟩
  · intro i
    by_cases h : i = 0
    · simp [h]
    rw [eval_mul,eval_X]
    exact mul_nonneg (Nat.cast_nonneg i) (hp i (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
  · intro i
    by_cases h : i = 0
    · simpa [h] using hzero
    have hi : 1 ≤ (i:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    rw [eval_sub,eval_mul,eval_C,hH,eval_mul,eval_sub,eval_X,eval_C,eval_mul,eval_X]
    have hh := mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr hi)) (hp i hi)
    linarith

private lemma remove_root {r : ℝ} {d : ℕ} (hL : Admissible r d)
    {H : ℝ[X]} (hF : Contact r (X * H)) (hd : (X * H).natDegree ≤ d)
    {a : ℝ} (ha : a < 1) (hz : H.eval a = 0) :
    ∃ G : ℝ[X], Contact r G ∧ G.natDegree < (X * H).natDegree := by
  obtain ⟨V,hV⟩ := dvd_iff_isRoot.mpr (show H.IsRoot a from hz)
  have he : X * H = (X - C a) * (X * V) := by rw [hV,mul_left_comm]
  have hn : X * V ≠ 0 := fun h => hF.1 (by rw [he,h,mul_zero])
  have hl : (X * V).natDegree < (X * H).natDegree := by
    rw [he,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C]
    omega
  have hg : Grid (X * V) := by
    intro i
    by_cases h : i = 0
    · simp [h]
    have hi : 1 ≤ (i:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hp := hF.2.1 i
    rw [he,eval_mul,eval_sub,eval_X,eval_C] at hp
    exact nonneg_of_mul_nonneg_right hp (sub_pos.mpr (ha.trans_le hi))
  refine ⟨_, hF.dominated hL hd hn (hl.le.trans hd) hg (sub_pos.mpr ha) ?_, hl⟩
  intro i
  by_cases h : i = 0
  · simp [h]
  have hi : 1 ≤ (i:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [he, eval_sub, eval_mul, eval_sub, eval_X, eval_C, eval_mul (p := C (1-a)), eval_C]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by linarith : 1-a ≤ (i:ℝ)-a) (hg i))


lemma first_contact {r : ℝ} {d : ℕ} (hr : 0 < r) (hL : Admissible r d)
    (hex : ∃ F : ℝ[X], Contact r F ∧ F.natDegree ≤ d) :
    ∃ H : ℝ[X], Contact r (X * H) ∧ (X * H).natDegree ≤ d ∧
      Even (X * H).natDegree ∧ ∀ G : ℝ[X], Contact r G → (X * H).natDegree ≤ G.natDegree := by
  classical
  have hn : ∃ n : ℕ, ∃ F : ℝ[X], Contact r F ∧ F.natDegree = n := by
    obtain ⟨F,hF,_⟩ := hex
    exact ⟨_,F,hF,rfl⟩
  obtain ⟨F,hF,he⟩ := Nat.find_spec hn
  have hmin (G : ℝ[X]) (hG : Contact r G) : F.natDegree ≤ G.natDegree := by
    rw [he]
    exact Nat.find_min' hn ⟨G,hG,rfl⟩
  have hd : F.natDegree ≤ d := by
    obtain ⟨G,hG,hg⟩ := hex
    exact (hmin G hG).trans hg
  obtain ⟨H,hH,he'⟩ := move_root hr hL hF hd
  have hd' := he'.le.trans hd
  refine ⟨H,hH,hd',?_,fun G hG => he'.le.trans (hmin G hG)⟩
  by_contra hodd
  have hne : H ≠ 0 := fun h => hH.1 (by rw [h,mul_zero])
  have hev : Even H.natDegree := by
    rw [natDegree_X_mul hne,Nat.even_iff] at hodd
    rw [Nat.even_iff]
    omega
  have hl : 0 < H.leadingCoeff := by
    simpa [leadingCoeff_mul] using grid_lead hH.1 hH.2.1
  obtain ⟨x,hx,hx',hneg⟩ := hH.dip hr hL hd'
  rw [eval_mul,eval_X] at hneg
  have hn' := neg_of_mul_neg_right hneg hx.le
  have ht := tendsTo_atBot_div_nhds_one hne
  obtain ⟨y, hy, hyx⟩ :=
    ((ht.eventually (lt_mem_nhds zero_lt_one)).and (eventually_le_atBot x)).exists
  have hy' : 0 < H.eval y :=
    ((div_pos_iff.mp hy).resolve_right
      (fun h => h.2.not_ge (mul_nonneg hl.le (hev.pow_nonneg y)))).1
  obtain ⟨a,ha,hfa⟩ := intermediate_value_Icc' hyx (grid_continuous H).continuousOn
    (show (0:ℝ) ∈ Set.Icc (H.eval x) (H.eval y) from ⟨hn'.le,hy'.le⟩)
  obtain ⟨G,hG,hlt⟩ := remove_root hL hH hd' (ha.2.trans_lt hx') hfa
  exact hlt.not_ge (he'.le.trans (hmin G hG))

end Threshold

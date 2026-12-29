import Budget

noncomputable section
namespace WorstFit
open Multiset
open scoped Classical
variable {s t u v x y : ℝ} {B C L P R U W : Bins}

variable {a d : Scale}

theorem debt_nn (a : Scale) (B : Bins) : 0 ≤ debt a B := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons v B ih =>
    rw [dcons]
    exact add_nonneg (sub_nonneg.mpr (le_oneF a v)) ih

theorem debt_le (a : Scale) (h : C = B + P) : debt a B ≤ debt a C := by
  rw [h,show debt a (B+P) = debt a B + debt a P by simp [debt]]
  exact le_add_of_nonneg_right (debt_nn _ _)

theorem oneLeft (hv : Split C) (h : 1/2 < x) :
    ∃ a : Scale, a.t < x ∧ debt a C ≤ 1 := by
  have ht : (1:ℝ)/2 < min x (2/3) := lt_min h (by norm_num)
  by_cases k : ∀ u ∈ C, 1/2 < u
  · obtain ⟨t,l,r,hh⟩ := above k ht
    rw [lt_min_iff] at r
    let d := scale l r.2
    exact ⟨d,r.1,by rw [fullDebt (show All d.t C from hh)]; norm_num⟩
  obtain ⟨u,hu⟩ := not_forall.mp k
  obtain ⟨hu,ku⟩ := Classical.not_imp.mp hu
  have ku := le_of_not_gt ku
  obtain ⟨R,rfl⟩ := extract hu
  have hr : ∀ v ∈ R, 1/2 < v := fun v hv' => by linarith [hv u R rfl v hv']
  obtain ⟨t,l,r,hh⟩ := above hr ht
  rw [lt_min_iff] at r
  let d := scale l r.2
  exact ⟨d,r.1,by
    rw [dcons,fullDebt (show All d.t R from hh)]
    linarith [nonnegF d u]⟩

theorem forcedPart (hf : ∀ u ∈ C, 1 < u+x) (eq : C = B + P) :
    ∀ u ∈ B, 1 < u+x := fun u hu => hf u (eq ▸ mem_add.mpr (Or.inl hu))

theorem locked (e : Exception a u B) (hf : ∀ v ∈ B, 1 < v+x) (h : u+x ≤ 1) :
    All a.t B := by
  rcases e with g|⟨v,R,rfl,k,_⟩
  · exact g
  linarith [hf v (mem_cons_self ..)]

/-- It suffices to have strict slack less than one before rounding. -/
theorem rounded (h : 2*num C < 3*num W+1) : 2*num C ≤ 3*num W := by
  unfold num at *
  norm_cast at *
  omega

theorem lastLarge (hv : Split C) (acc : ∀ a, Account a W C)
    (hf : ∀ v ∈ C, 1 < v+x) (hx : 1/2 < x) (m : Step true x W U) :
    2*num (x ::ₘ C) ≤ 3*num U := by
  obtain ⟨a,ax,ha⟩ := oneLeft hv hx
  obtain ⟨B,P,e,g,h⟩ := acc a
  have hb := (debt_le a e).trans ha
  rw [num_cons]
  cases m with
  | start _ _ => rw [num_cons]; linarith [upperBudget a B W]
  | add v L fit _ =>
    have lo : v < 1-a.t := by linarith
    have all := locked (g v (mem_cons_self ..) lo) (forcedPart hf e) fit
    rw [bcons,lowH lo all,fullDebt all] at h
    rw [num_cons]
    linarith [upperBudget a B L]

/-- The scale is chosen strictly above 1-x, even for an exact fit. -/
theorem prepScale (hf : ∀ v ∈ C, 1 < v+x) (hx : 1/3 < x) (h : x ≤ 1/2) :
    ∃ a : Scale, 1-x < a.t ∧ All a.t C := by
  obtain ⟨t,l,r,k⟩ := above (s:=1-x) (t:=2/3) (B:=C)
    (by intro v hv; linarith [hf v hv]) (by linarith)
  exact ⟨scale (show 1/2 < t by linarith) r,l,k⟩

theorem lastMiddle (acc : ∀ a, Account a W C) (hf : ∀ v ∈ C, 1 < v+x)
    (hx : 1/3 < x) (h : x ≤ 1/2) (m : Step true x W U) :
    2*num (x ::ₘ C) ≤ 3*num U := by
  obtain ⟨a,ax,ha⟩ := prepScale hf hx h
  obtain ⟨B,P,e,_,k⟩ := acc a
  rw [fullDebt (show All a.t B from fun v hv => ha v (e ▸ mem_add.mpr (Or.inl hv)))] at k
  apply rounded
  rw [num_cons]
  cases m with
  | start _ _ => rw [num_cons]; linarith [upperBudget a B W]
  | add v L fit _ =>
    rw [bcons] at k
    rw [num_cons]
    linarith [belowH (a:=a) B (show v < a.t by linarith),upperBudget a B L]

end WorstFit
end

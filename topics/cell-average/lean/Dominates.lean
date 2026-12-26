import Normalized

noncomputable section
namespace CellAverage
variable {k : ℕ} {θ : ℝ} {q : Poly}

theorem Degree.neg {p : Poly} (h : Degree k p) : Degree k (fun w => - p w) := by
  induction h with
  | zero => simpa only [neg_zero] using (Degree.zero (k:=k))
  | step i j a d _ ih =>
    simp only [neg_add,← neg_mul]
    exact .step i j (-a) d ih

theorem nonvanishing (dq : Degree (k/2) q) (e : 0 < area (square q)) :
    ∃ x y, val q x y ≠ 0 := by
  by_contra! h
  have t : positive k (fun w => -square q w) := by
    refine ⟨dq.sq.neg,?_⟩
    intro x y _ _ _ _
    change 0 ≤ -val (square q) x y
    rw [dq.evalSquare,h]
    norm_num
  exact e.not_ge (neg_nonneg.mp (area_nonneg t))

theorem Dominates.boundary (h : Dominates k θ q) (e : 0 < area (square q)) :
    0 < CellAverage.boundary θ (square q) := by
  let p : Poly := fun w => w 0 0
  have t : positive k p := by
    constructor
    · simpa only [one_mul,add_zero,p] using
        (Degree.step 0 0 1 (by omega : 0+0 ≤ k) Degree.zero)
    · intro x y _ _ _ _
      simp [val,p]
  have a : area p = 1 := by norm_num [area,p,moment,endPt]
  have b : CellAverage.boundary θ p = 2 := by
    unfold CellAverage.boundary edgeX edgeY p
    norm_num [moment,endPt]
  have v := h p t
  rw [a,b] at v
  linarith only [v,e]

theorem Dominates.claim (h : Dominates k θ q) (e : 0 < area (square q))
    (dq : Degree (k/2) q) (lo : -1 ≤ θ) (hi : θ ≤ 1) : Claim k θ := by
  have b := h.boundary e
  let a := area (square q) / CellAverage.boundary θ (square q)
  have aux (S : Poly → Prop) (sq : S (square q)) (s : ∀ p, S p → positive k p) :
      sInf (ratios θ S) = a := by
    have hr : IsLeast (ratios θ S) a := by
      refine ⟨⟨square q,sq,b.ne',rfl⟩,?_⟩
      rintro v ⟨p,hp,d,rfl⟩
      have g := s p hp
      exact (div_le_div_iff₀ b ((boundary_nonneg g lo hi).lt_of_ne d.symm)).mpr (h p g)
    exact hr.csInf_eq
  have t := aux (positive k) dq.positiveSquare (fun _ h => h)
  have r := aux (squares k) ⟨q,dq,rfl⟩ (by rintro _ ⟨p,d,rfl⟩; exact d.positiveSquare)
  exact ⟨t.trans r.symm,q,dq,nonvanishing dq e,dq.positiveSquare,b.ne',t.symm⟩

end CellAverage

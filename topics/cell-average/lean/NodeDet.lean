import Difference

noncomputable section
namespace CellAverage

variable {n : ℕ} {p q b : Poly} {x y s r : ℝ}

theorem Degree.telescope (hp : Degree n p) (x y s r : ℝ) :
    (x-s)*val (CellAverage.dx s p) x y + (y-r)*val (CellAverage.dy s r p) x y =
      val p x y - val p s r := by
  induction hp with
  | zero => simp [val,CellAverage.dx,CellAverage.dy]
  | step i j c _ _ ih =>
    have a := difference_value s x (y^j) i
    have d : (y-r)*difference r (fun h => y^h) j = y^j-r^j := by
      simpa using difference_value r y 1 j
    dsimp only [val,CellAverage.dx,CellAverage.dy] at ih ⊢
    simp only [pow_zero,one_mul] at ih ⊢
    linarith only [ih,congrArg (c*·) a,congrArg ((c*s^i)*·) d]

theorem det_degree (dq : Degree n q) (db : Degree (n+1) b) (s r : ℝ) :
    Degree (2*n) (detPoly q b s r) := by
  have a := ((dq.dx s).product (db.dy s r)).mono (show n-1+(n+1-1) ≤ 2*n by omega)
  have e := ((db.dx s).product (dq.dy s r)).mono (show n+1-1+(n-1) ≤ 2*n by omega)
  unfold detPoly
  simpa only [neg_one_mul,sub_eq_add_neg] using a.plus (e.constMul (-1))

theorem det_val (dq : Degree n q) (db : Degree (n+1) b) (s r x y : ℝ) :
    val (detPoly q b s r) x y = val (dx s q) x y * val (dy s r b) x y -
       val (dx s b) x y * val (dy s r q) x y :=
  congrArg₂ (· - ·) ((dq.dx s).evalProduct (db.dy s r) x y)
    ((db.dx s).evalProduct (dq.dy s r) x y)


theorem det_self (dq : Degree n q) (db : Degree (n+1) b) (s r : ℝ) :
    val (detPoly q b s r) s r = jac q b s r := by
  rw [det_val dq db, dx_self, dy_self, dx_self, dy_self]
  rfl

theorem det_vanish (dq : Degree n q) (db : Degree (n+1) b)
    (a : val q s r = 0) (c : val b s r = 0) (au : val q x y = 0)
    (cu : val b x y = 0) (ne : x ≠ s ∨ y ≠ r) :
    val (detPoly q b s r) x y = 0 := by
  rw [det_val dq db]
  have f := dq.telescope x y s r
  have g := db.telescope x y s r
  rw [a,au,sub_self] at f
  rw [c,cu,sub_self] at g
  rcases ne with e|e
  · apply mul_left_cancel₀ (sub_ne_zero.mpr e)
    linarith only [congrArg (val (dy s r b) x y * ·) f, congrArg (val (dy s r q) x y * ·) g]
  · apply mul_left_cancel₀ (sub_ne_zero.mpr e)
    linarith only [congrArg (val (dx s q) x y * ·) g, congrArg (val (dx s b) x y * ·) f]
end CellAverage

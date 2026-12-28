import LQuestion
import LUtility

/-! Convert edge determinant inequalities into an upper bound on total revenue. -/
noncomputable section
namespace Sens
set_option maxHeartbeats 1500000

def bill (k x : Four) := k.a*x.a + k.b*x.b + k.c*x.c + k.d*x.d

theorem optimal_of_support {k z x : Four} {w : W}
    (feas : Feasible z x w) (rank : RankOne w)
    (ha : Supported k.a z.a x.a) (hb : Supported k.b z.b x.b)
    (hc : Supported k.c z.c x.c) (hd : Supported k.d z.d x.d)
    (support : ∀ q v, Feasible z q v → bill k q ≤ bill k x) :
    Optimal EV.utility z x w := by
  refine ⟨feas, rank, ?_⟩
  intro q v hf
  have h := support q v hf
  obtain ⟨a,ea⟩ := ha _ hf.1.1 hf.1.2.1
  obtain ⟨b,eb⟩ := hb _ hf.2.1.1 hf.2.1.2.1
  obtain ⟨c,ec⟩ := hc _ hf.2.2.1.1 hf.2.2.1.2.1
  obtain ⟨d,ed⟩ := hd _ hf.2.2.2.1.1 hf.2.2.2.1.2.1
  unfold bill at h
  unfold welfare at *
  unfold value
  constructor
  · linarith only [h,a,b,c,d]
  intro e
  have e1 := ea (by linarith only [a,b,c,d,e,h])
  have e2 := eb (by linarith only [a,b,c,d,e,h])
  have e3 := ec (by linarith only [a,b,c,d,e,h])
  have e4 := ed (by linarith only [a,b,c,d,e,h])
  cases q; cases x
  simp_all only

theorem edge {d x e : ℝ} (hd : 0 < d) (he : 0 < e) (h : x^2 ≤ d*e)
    (a b : ℝ) :
    2*a*b*x ≤ b^2*d + a^2*e := by
  have hj := mul_le_mul_of_nonneg_left h (sq_nonneg (2*a*b))
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (sq_nonneg _) hd.le)
    (mul_nonneg (sq_nonneg _) he.le))
  linarith only [hj, sq_nonneg (b^2*d-a^2*e)]

def form (k : Four) (w : W) :=
  k.a*(w.x01 - 7/4*w.d1) + (k.b+k.a/2)*w.x12 - 3*(k.b-k.a/4)*w.d2 +
  (k.c+k.b-k.a/2)*w.x23 - (k.c-k.a/4)*w.d3 +
  (k.d+k.b-k.a/2)*w.x24 - (k.d-k.a/4)*w.d4

theorem expansion (k : Four) {x : Four} {w : W} (h : Balance x w) :
    bill k x = form k w := by
  obtain ⟨a,b,c,d⟩ := h
  unfold loss at a b
  unfold bill form
  linarith only [congrArg (k.a * ·) a, congrArg ((k.b-k.a) * ·) b,
    congrArg ((k.c-k.b) * ·) c, congrArg ((k.d-k.b) * ·) d]

def matrix (u v : ℝ) : W := ⟨196,100,u^2,v^2,252,140,10*u,10*v⟩

def Dual (k : Four) (u v : ℝ) : Prop :=
  0 ≤ k.a ∧ 0 ≤ k.b+k.a/2 ∧ 0 ≤ k.c-k.a/4 ∧ 0 ≤ k.d-k.a/4 ∧
  k.c+k.b-k.a/2 = u/5*(k.c-k.a/4) ∧
  k.d+k.b-k.a/2 = v/5*(k.d-k.a/4) ∧
  18/28*k.a + 10/28*(k.b+k.a/2) ≤ 7/4*k.a ∧
  14/20*(k.b+k.a/2) + u^2/100*(k.c-k.a/4) + v^2/100*(k.d-k.a/4)
    ≤ 3*(k.b-k.a/4)

theorem support {k z x : Four} {u v : ℝ} (h : Dual k u v)
    (hx : Balance x (matrix u v)) (q : Four) (w : W) (hf : Feasible z q w) :
    bill k q ≤ bill k x := by
  obtain ⟨_,_,_,_,⟨h1,_⟩,⟨h2,_⟩,⟨h3,_⟩,⟨h4,_⟩,hb,e1,e2,e3,e4⟩ := hf
  obtain ⟨a,b,c,d,l,r,g1,g2⟩ := h
  have p1 : 0 < w.d1 := by linarith
  have p2 : 0 < w.d2 := by linarith
  have t1 := mul_le_mul_of_nonneg_left (edge (by norm_num) p1 e1 18 14)
    (div_nonneg a (by norm_num : (0:ℝ) ≤ 504))
  have t2 := mul_le_mul_of_nonneg_left (edge p1 p2 e2 14 10)
    (div_nonneg b (by norm_num : (0:ℝ) ≤ 280))
  have t3 := mul_le_mul_of_nonneg_left (edge p2 (by linarith) e3 10 u)
    (div_nonneg c (by norm_num : (0:ℝ) ≤ 100))
  have t4 := mul_le_mul_of_nonneg_left (edge p2 (by linarith) e4 10 v)
    (div_nonneg d (by norm_num : (0:ℝ) ≤ 100))
  rw [expansion k hb, expansion k hx]
  unfold form
  rw [l,r]
  dsimp only [matrix]
  linarith only [t1,t2,t3,t4,mul_le_mul_of_nonneg_right g1 (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_right g2 (sub_nonneg.mpr h2)]

end Sens

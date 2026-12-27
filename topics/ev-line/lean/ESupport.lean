import ERoot

/-! A supporting price bounds utility throughout the relaxed feasible region. -/
noncomputable section
namespace EV

theorem buses {z q : Three} {v : W} (h : Balance z q v) :
    z.a*q.a = v.x01 - 2*v.d1 + v.x12 ∧
    z.b*q.b = v.x12 - 2*v.d2 + v.x23 ∧
    z.c*q.c = v.x23 - v.d3 := by
  obtain ⟨h1,h2,h3⟩ := h
  unfold loss at h1 h2
  constructor
  · linarith
  constructor <;> linarith

theorem edge {d x e : ℝ} (hd : 0 < d) (he : 0 < e) (h : x^2 ≤ d*e)
    (a b : ℝ) :
    2*a*b*x ≤ b^2*d + a^2*e := by
  have hj := mul_le_mul_of_nonneg_left h (sq_nonneg (2*a*b))
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (sq_nonneg _) hd.le)
    (mul_nonneg (sq_nonneg _) he.le))
  linarith only [hj, sq_nonneg (b^2*d-a^2*e)]

def bill (k z q : Three) := k.a*(z.a*q.a)+k.b*(z.b*q.b)+k.c*(z.c*q.c)

theorem tangent {k z p q : ℝ} (hk : 0 < k) (hz : 0 < z)
    (hp : p = (48/k)^2) (hq : 0 ≤ q) :
    48*(z*utility q-z*utility p) ≤ k*(z*q)-k*(z*p) ∧
    (48*(z*utility q-z*utility p) = k*(z*q)-k*(z*p) → q = p) := by
  have r : root p = 48/k := by
    rw [hp]; exact root_sq (div_pos (by norm_num) hk).le
  have s : k*root p = 48 := by rw [r]; field_simp
  have u := (root_spec hq).2
  have v : root p^2 = p := by rw [r, ← hp]
  have eq : k*(z*q)-k*(z*p)-48*(z*utility q-z*utility p) =
      k*z*(root q-root p)^2 := by
    unfold utility
    calc
      _ = k*(z*(root q)^2)-k*(z*(root p)^2)-
          (k*root p)*(z*(2*root q)-z*(2*root p)) := by rw [u, v, s]
      _ = _ := by ring
  refine ⟨sub_nonneg.mp (eq.symm ▸ mul_nonneg (mul_pos hk hz).le (sq_nonneg _)), ?_⟩
  intro h
  by_contra hn
  have hr : root q - root p ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at u
    exact hn (u.symm.trans v)
  linarith only [eq,h,mul_pos (mul_pos hk hz) (sq_pos_of_ne_zero hr)]

def Prices (k z p : Three) : Prop :=
  (0 < k.a ∧ 0 < k.b ∧ 0 < k.c) ∧ (0 < z.a ∧ 0 < z.b ∧ 0 < z.c) ∧
  p.a = (48/k.a)^2 ∧ p.b = (48/k.b)^2 ∧ p.c = (48/k.c)^2

theorem certify {g : Grid} {k z p : Three} {w : W}
    (feas : Feasible g z p w) (rank : RankOne g w)
    (hk : Prices k z p)
    (bound : ∀ (q : Three) (v : W), Feasible g z q v → bill k z q ≤ bill k z p) :
    Optimal g utility z p w := by
  obtain ⟨⟨h1,h2,h3⟩,⟨i1,i2,i3⟩,j1,j2,j3⟩ := hk
  suffices h : ∀ (q : Three) (v : W), Feasible g z q v → Dominates utility z p q from
    ⟨feas,rank,fun q v hf _ => h q v hf,h⟩
  intro q v hf
  have b := bound q v hf
  obtain ⟨a1,e1⟩ := tangent h1 i1 j1 hf.1.1
  obtain ⟨a2,e2⟩ := tangent h2 i2 j2 hf.2.1.1
  obtain ⟨a3,e3⟩ := tangent h3 i3 j3 hf.2.2.1.1
  unfold bill at b
  unfold Dominates value
  constructor
  · linarith only [a1,a2,a3,b]
  intro eq
  have ea := e1 (by linarith only [eq,a1,a2,a3,b])
  have eb := e2 (by linarith only [eq,a1,a2,a3,b])
  have ec := e3 (by linarith only [eq,a1,a2,a3,b])
  cases q; cases p
  simp_all only

end EV

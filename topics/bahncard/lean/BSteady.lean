import BUnique

/-! At the optimum, the stopped path continues as a solution. -/
noncomputable section
namespace Card
variable {m : Market} {f : Fn} {h l a b s t r x y : ℝ} {N : ℕ}

structure Steady (m : Market) (l : ℝ) (f : Fn) (r : ℝ) : Prop
    extends Landed m l f r where
  target : f r = limit m l
  late : 1 ≤ r
  rich : 1-m.p ≤ f (r-1)

lemma Root.steady (R : Root m h N x) : ∃ r, Steady m x (path m h x) r := by
  obtain ⟨r,H⟩ := (path_spec m R.safe.1 R.int.unit).land R.safe R.int.unit R.int.1 R.horizon
  have e := (R.classify R.int H).2.2.mpr rfl
  have q : Quiet m x (path m h x) r :=
    H.stop.resolve_left (fun ht => by linarith [limit_lt m R.int.1])
  refine ⟨r,H,e,q.1,?_⟩
  rw [limit_eq] at e
  linarith [q.2,min_le_left (path m h x (r-1)) (1-m.p)]

lemma Steady.top (H : Steady m l f r) (t : ℝ) : f t ≤ limit m l := by
  rcases le_total t r with tr|tr
  · exact (H.law.mono tr).trans_eq H.target
  · rw [H.flat t tr,H.target]

lemma Steady.delayed (H : Steady m l f r) (rt : r ≤ t) :
    1-m.p ≤ f (t-1) := H.rich.trans (H.law.mono (sub_le_sub_right rt 1))

lemma Steady.tailcut (H : Steady m l f r) (rt : r ≤ t) : Cut m f t 1 := by
  apply cut_one
  linarith [H.delayed rt,H.law.top t]

lemma Steady.all_equal (H : Steady m l f r) (ht : 0 ≤ t) : EqualAt m l f t := by
  rcases le_total t r with tr|rt
  · exact H.pre.eq t ht tr
  have ub := one_upper (m := m) (l := l) H.law H.late rt
  have lb := one_lower (m := m) (l := l) H.law H.late rt
  have ft := H.flat t rt
  have n : f r - (1-m.p) - drift m l = 0 := by
    rw [H.target,limit_eq]
    ring
  rw [ft,min_eq_right H.rich,n,mul_zero] at ub
  rw [min_eq_right (H.delayed rt),n,mul_zero] at lb
  rw [gain_cost,gain_cost] at ub lb
  have e := H.pre.eq r H.pos.le le_rfl 1 (H.tailcut le_rfl)
  intro a ha
  rw [ha.same H.law (H.tailcut rt)]
  linarith

lemma Steady.all_system (H : Steady m l f r) (ht : 0 ≤ t) : SystemAt m l f t := by
  rcases lt_or_ge t r with tr|rt
  · exact H.shot.ode t ht tr
  have hr : Rate f t 0 := by
    intro ε he
    refine ⟨1,zero_lt_one,?_⟩
    intro y ty _
    rw [H.flat y (rt.trans ty.le),H.flat t rt]
    constructor <;> linarith [mul_pos he (sub_pos.mpr ty)]
  have d := H.delayed rt
  rw [SystemAt,ite_eq_right (not_lt_of_ge (H.late.trans rt))]
  rcases d.eq_or_lt with e|lt
  · rw [ite_eq_right e.ge.not_gt,ite_eq_left (H.tailcut rt).right]
    have zero : f t - f (t-1) - m.p*(1-m.b*l) = 0 := by
      rw [H.flat _ rt,H.target,← e,limit]
      ring
    rwa [zero]
  · rw [ite_eq_left lt]
    have zero : f t - 1 + m.b*m.p*l = 0 := by
      rw [H.flat _ rt,H.target,limit]
      ring
    rwa [zero]

end Card

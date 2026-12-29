import Compensate

noncomputable section
namespace Routing.System
variable {M : System} {D g : ℝ} {v : Table}

theorem Xright (D : ℝ) (v : Table) {j} (h : j < M.b) :
    B v M.a j = M.X D v M.a j + M.T D j - (M.P-M.q) := by
  simp only [X, lt_self_iff_false, ite_false, ite_eq_left h]
  ring

theorem Xnear (D : ℝ) (v : Table) {j} (M : System) (ha : 0 < M.a) :
    B v (M.a-1) j = M.X D v (M.a-1) j + M.T D j - G v (M.a-1) j := by
  simp only [X, B, A, G, ite_eq_left (show M.a-1 < M.a by omega)]
  ring

theorem right_arrivals (D : ℝ) (v : Table) {j} (hj : j < M.b) :
    M.h*B (M.high v) M.a j + M.l*B (M.forced v) M.a j =
    (M.h+M.l) * (M.X D v M.a (j+1) + M.T D (j+1) - (M.P-M.q)) +
      (if j+1 < M.b then 0 else M.l*(M.r-M.q)) := by
  by_cases h : j+1 < M.b
  · rw [ite_eq_left h, ← Xright D v h]
    simp only [high, forced, B, ite_eq_left h, ite_eq_left hj, lt_self_iff_false,
      ite_false]
    ring
  have e : j+1 = M.b := by omega
  simp only [B, high, forced, ite_eq_left hj, e, X, lt_self_iff_false, ite_false, T_last]
  ring

theorem Xedge (e : M.Bellman D g v) (ha : 0 < M.a) {j} (hj : j < M.b) :
    M.lhs D (M.X D v) M.a j =
      (M.h+M.l)*M.X D v M.a (j+1) + M.src D v j := by
  have r := vertical e (le_refl M.a) hj
  rw [right_arrivals D v hj] at r
  unfold lhs at r
  rw [Xright D v hj, Xnear D v M ha,
    Xright D v (show j-1 < M.b by omega)] at r
  have t : M.T D (j+1) = M.T D j - M.inc D j := by
    linarith only [(profile_step D hj).1]
  rw [t] at r
  unfold lhs src remn
  linarith only [r,tprev D hj.le]

end Routing.System
end
